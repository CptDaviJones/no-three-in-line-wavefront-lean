import Conjectures.NoThreeInLine.DensityGain.JointScanLineMoment
import Conjectures.NoThreeInLine.DensityGain.JointScanLineFactor

namespace Wavefront.JointScan.Mixed

open Finset
open Paper (Policy)
open scoped Classical

private def primHeight (x y : ℕ) := max x y / x.gcd y

private theorem scale_height (a b k : ℕ) (hk : k ≠ 0) :
    primHeight (k*a) (k*b) = primHeight a b := by
  unfold primHeight
  rw [Nat.mul_max_mul_left, Nat.gcd_mul_left, Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero hk)]

private theorem equal_height {a b c d : ℕ} (h : a*d=b*c) (hn : a ≠ 0 ∨ b ≠ 0)
    (hn' : c ≠ 0 ∨ d ≠ 0) : primHeight a b = primHeight c d := by
  by_cases ha : a = 0
  · subst a
    have hb := hn.resolve_left (by simp)
    have hc : c = 0 := by simpa [hb] using h.symm
    subst c
    have hd := hn'.resolve_left (by simp)
    simp [primHeight,Nat.div_self (Nat.pos_of_ne_zero hb),Nat.div_self (Nat.pos_of_ne_zero hd)]
  · have hc : c ≠ 0 := by
      intro hh
      subst c
      simp [ha,hn'.resolve_left (by simp)] at h
    rw [← scale_height a b c hc,← scale_height c d a ha]
    rw [Nat.mul_comm c a, Nat.mul_comm c b, ← h]

theorem carrier_height {a b v x : Point} (hab : a ≠ b) (hvx : v ≠ x)
    (hv : Paper.col a b v) (hx : Paper.col a b x) :
    Paper.lineHeight v x = Paper.lineHeight a b := by
  let vx := (v.1:ℤ)-x.1
  let vy := (v.2:ℤ)-x.2
  let ax := (a.1:ℤ)-b.1
  let ay := (a.2:ℤ)-b.2
  have he : vx*ay = vy*ax := by
    dsimp [vx,ay,vy,ax]
    unfold Paper.col at hv hx
    linear_combination hv-hx
  apply equal_height
  · simpa only [Int.natAbs_mul] using congrArg Int.natAbs he
  · by_contra! h
    simp [Int.natAbs_eq_zero] at h
    exact hvx (Prod.ext (by omega) (by omega))
  · by_contra! h
    simp [Int.natAbs_eq_zero] at h
    exact hab (Prod.ext (by omega) (by omega))

theorem carrier_geom {a b v x : Point} (hab : a ≠ b) (hvx : v ≠ x)
    (hv : Paper.col a b v) (hx : Paper.col a b x) (H : ℕ) (h : List Visit) :
    Paper.geom H v h x = if Paper.occupation a b h = 0 then
      (if Paper.lineHeight a b ≤ H then 1/2 else 0) else 1 := by
  classical
  have he : Paper.occupied v x h ↔ Paper.occupation a b h ≠ 0 := by
    rw [Paper.occupation, ← Nat.pos_iff_ne_zero,Finset.card_pos]
    constructor
    · rintro ⟨y,hy,hy'⟩
      exact ⟨y,mem_filter.mpr ⟨hy,carrier_of_two hv hx hvx hy'⟩⟩
    · rintro ⟨y,hy⟩
      obtain ⟨hy1,hy2⟩ := mem_filter.mp hy
      exact ⟨y,hy1,Paper.col_of_same hab hv hx hy2⟩
  simp only [Paper.geom,he,carrier_height hab hvx hv hx]
  split_ifs <;> simp_all

noncomputable def keptLine (P : Policy) (a b v : Point) (h : List Visit) : ℝ :=
  stoppedWeight (untilTrial (masked P (fun i x => !(omitCarrier a b i x))) v) h

noncomputable def share (P : Policy) (a b v : Point) : List Visit → ℝ
  | [] => 0
  | e :: past => share P a b v past +
      (if e.point = v ∧ e.result ≠ .skipped then e.chance / (Paper.lineTrace P.H a b past).F else 0)

private theorem kept_update (P : Policy) (a b v : Point) (h : List Visit) (e : Visit) :
    keptLine P a b v (e::h) = keptLine P a b v h * Paper.factor
      (untilTrial (masked P (fun i x => !(omitCarrier a b i x))) v h e.point) e := rfl

/-- While v is still live and untried, its deleted subproduct is exactly
the common line account before the current update. -/
private theorem kept_step {n : ℕ} (P : Policy) (m : Point → ℝ) (a b v : Point)
    (hab : a ≠ b) (hv : Paper.col a b v) (x : Point) (s o : State n)
    (he : Step (Paper.paperRule P m) x s o)
    (hi : (Paper.ledger P v s.history).phase = .live → tried v s.history = false →
      keptLine P a b v s.history = (Paper.lineTrace P.H a b s.history).F)
    (hl' : (Paper.ledger P v o.history).phase = .live) (ht' : tried v o.history = false) :
    keptLine P a b v o.history = (Paper.lineTrace P.H a b o.history).F := by
  classical
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p)
      (hl : (Paper.ledger P v (⟨x,p.val,d⟩ :: s.history)).phase = .live)
      (ht : tried v (⟨x,p.val,d⟩ :: s.history) = false) :
      keptLine P a b v (⟨x,p.val,d⟩ :: s.history) =
        (Paper.lineTrace P.H a b (⟨x,p.val,d⟩ :: s.history)).F := by
    have hprev := (Paper.live_step hl).1
    have ht0 := (Bool.or_eq_false_iff.mp ht).2
    have hvx : v ≠ x := by intro hh; simp [tried,hh,hd] at ht
    rw [kept_update,hi hprev ht0]
    by_cases hc : Paper.col a b x
    · have hocc := Paper.trial_unsaturated P m hab hc s p hp
      simp [Paper.lineTrace,hd,hc,hocc,untilTrial,hvx.symm,ht0,masked,omitCarrier,
        Paper.raw,hprev,carrier_geom hab hvx hv hc]
    · simp [Paper.lineTrace,hc,untilTrial,hvx.symm,ht0,masked,omitCarrier,Paper.factor_zero]
  cases he with
  | skip he =>
    rw [kept_update]
    simpa [Paper.factor,Paper.lineTrace] using hi (Paper.live_step hl').1 (by simpa [tried] using ht')
  | failure p hp => exact branch p .failure (by decide) hp hl' ht'
  | success p hp _ => exact branch p .success (by decide) hp hl' ht'



private structure AccountOk (P : Policy) (m : Point → ℝ) (a b v : Point) (β : ℝ)
    (h : List Visit) : Prop where
  kept : (Paper.ledger P v h).phase = .live → tried v h = false →
    keptLine P a b v h = (Paper.lineTrace P.H a b h).F
  equal : lineTerm P m a b v h = share P a b v h
  bounds : 0 ≤ lineTerm P m a b v h ∧ lineTerm P m a b v h ≤ 2*β

private theorem update_account {n : ℕ} (P : Policy) (m : Point → ℝ) (a b v : Point)
    (hab : a ≠ b) (hv : Paper.col a b v) (β : ℝ) (x : Point) (s o : State n)
    (he : Step (Paper.paperRule P m) x s o) (hf : Paper.Fresh s.history) (hh : Paper.Half s.history)
    (hcap : ∀ p : Chance, Paper.paperRule P m s x = some p → p.val ≤ β)
    (hi : AccountOk P m a b v β s.history) : AccountOk P m a b v β o.history := by
  classical
  suffices h : lineTerm P m a b v o.history = share P a b v o.history ∧
      0 ≤ lineTerm P m a b v o.history ∧ lineTerm P m a b v o.history ≤ 2*β from
    ⟨kept_step P m a b v hab hv x s o he hi.kept,h.1,h.2⟩
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p) :
      let h := (⟨x,p.val,d⟩ : Visit)::s.history
      lineTerm P m a b v h = share P a b v h ∧
        0 ≤ lineTerm P m a b v h ∧ lineTerm P m a b v h ≤ 2*β := by
    dsimp only
    by_cases h : v = x
    · subst v
      obtain ⟨ht,hpw⟩ := compensatedRule_some (Paper.enabled P m) m (Paper.raw P) hp
      have hl : (Paper.ledger P x s.history).phase = .live := by
        unfold Paper.paperRule compensatedRule probabilityRule at hp
        split at hp
        next h => exact h.1.1.1
        next => contradiction
      have hn := Paper.trial_unsaturated P m hab hv s p hp
      have hF : 1/2 ≤ (Paper.lineTrace P.H a b s.history).F := by
        have hfb := Paper.unsaturated_factor P.H a b s.history hf hh
        rcases (show Paper.occupation a b s.history = 0 ∨ Paper.occupation a b s.history = 1 by omega)
          with h|h
        · linarith [hfb.1 h]
        · exact hfb.2 h
      have hkept := hi.kept hl ht
      have hsplit := factor_split P (omitCarrier a b) x s.history
      change _ = _ * keptLine P a b x s.history at hsplit
      have hfreeze := stoppedWeight_freeze (untilTrial (masked P (omitCarrier a b)) x)
        ⟨x,p.val,d⟩ s.history (by simp [untilTrial])
      have hterm : lineTerm P m a b x (⟨x,p.val,d⟩::s.history) =
          p.val/(Paper.lineTrace P.H a b s.history).F := by
        simp only [lineTerm,tried,decide_true,decide_eq_true hd,Bool.true_and,Bool.true_or,ite_true,hfreeze]
        rw [eq_div_iff (by linarith : (Paper.lineTrace P.H a b s.history).F ≠ 0),hpw,hsplit,hkept]
        ring
      have hz : share P a b x s.history = 0 := by simpa [lineTerm,ht] using hi.equal.symm
      rw [hterm]
      refine ⟨by simp [share,hd,hz],div_nonneg p.property.1 (by linarith),?_⟩
      apply (div_le_iff₀ (by linarith : 0 < (Paper.lineTrace P.H a b s.history).F)).mpr
      have hb : 0 ≤ β := p.property.1.trans (hcap p hp)
      nlinarith [hcap p hp,mul_nonneg hb (sub_nonneg.mpr hF)]
    · have hterm : lineTerm P m a b v (⟨x,p.val,d⟩::s.history) = lineTerm P m a b v s.history := by
        by_cases ht : tried v s.history = true
        · have hfz := stoppedWeight_freeze (untilTrial (masked P (omitCarrier a b)) v)
            ⟨x,p.val,d⟩ s.history (by simp [untilTrial,ht])
          simp [lineTerm,tried,h,ht,hfz]
        · simp [lineTerm,tried,h,ht]
      simpa [share,Ne.symm h,hterm] using And.intro hi.equal hi.bounds
  cases he with
  | skip he => simpa [lineTerm,tried,stoppedWeight,share] using And.intro hi.equal hi.bounds
  | failure p hp => exact branch p .failure (by decide) hp
  | success p hp _ => exact branch p .success (by decide) hp

theorem path_lineTerm {n : ℕ} (P : Policy) (m : Point → ℝ) (a b v : Point)
    (hab : a ≠ b) (hv : Paper.col a b v) (β : ℝ) (hβ : 0 ≤ β) (hh : β ≤ 1/2)
    (hK : 1 < P.limit) (order : List Point) (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ β)
    (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    lineTerm P m a b v o.history = share P a b v o.history ∧
        0 ≤ lineTerm P m a b v o.history ∧ lineTerm P m a b v o.history ≤ 2*β := by
  have run (order : List Point) (s o : State n) (p : Path (Paper.paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x*P.limit ≤ β)
      (hf : Paper.Fresh s.history) (hhist : Paper.Half s.history)
      (hi : AccountOk P m a b v β s.history) : AccountOk P m a b v β o.history := by
    induction p with
    | nil => exact hi
    | @cons x tail s s' o step rest ih =>
      have hm' := hm x (List.mem_cons_self ..)
      have cap (p : Chance) (hp : Paper.paperRule P m s x = some p) :=
        (Paper.trial_chance_le P m hK hm'.1 hp).trans hm'.2
      have hu := update_account P m a b v hab hv β x s s' step hf hhist cap hi
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy)) _ _ hu
      · exact Paper.path_fresh (Path.cons step (Path.nil s')) hf
      · cases step with
        | skip => exact (Paper.half_cons _ _).mpr ⟨by norm_num,hhist⟩
        | failure p hp | success p hp _ =>
          exact (Paper.half_cons _ _).mpr ⟨⟨p.property.1,(cap _ hp).trans hh⟩,hhist⟩
  have hi : AccountOk P m a b v β (initial n).history := by
    constructor
    · simp [initial,keptLine,stoppedWeight,Paper.lineTrace]
    · simp [initial,lineTerm,tried,share]
    · simp [initial,lineTerm,tried,hβ]
  have result := run order (initial n) o path hm (by trivial) (by simp [initial,Paper.Half]) hi
  exact ⟨result.equal,result.bounds⟩




private theorem share_sum {n : ℕ} (P : Policy) (a b : Point) (h : List Visit)
    (hb : ∀ e ∈ h, e.point ∈ board n) :
    (∑ i ∈ (board n).filter (Paper.col a b), share P a b i h) = (Paper.lineTrace P.H a b h).S := by
  classical
  induction h with
  | nil => simp [share,Paper.lineTrace]
  | cons e past ih =>
    have ih' := ih (fun f hf => hb f (List.mem_cons_of_mem _ hf))
    simp only [share,sum_add_distrib,ih']
    by_cases hd : e.result = .skipped
    · simp [hd,Paper.lineTrace]
    · have hboard := hb e (List.mem_cons_self ..)
      by_cases hc : Paper.col a b e.point <;> simp [hd,Paper.lineTrace,hc,hboard]

/-- Equation (118) for the actual cancellation test S, including the
last increment that triggers cancellation. The sitewise bound 2β and
every mixed-moment hypothesis have been discharged on the same scan. -/
theorem lineTrace_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (hab : a ≠ b) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β) (k : ℕ) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S ^ k) ≤
      Real.exp (4*(k.choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*
        (Paper.lineMass n m a b + k*(2*β))^k := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let S := (board n).filter (Paper.col a b)
  have hS (i : Point) (hi : i ∈ S) : Paper.col a b i := (mem_filter.mp hi).2
  have hc (o : State n) (ho : o ∈ T.support id) (i : Point) (hi : i ∈ S) :=
    path_lineTerm P m a b i hab (hS i hi) β hβ hhalf small.1 order
      (fun x hx => ⟨hm x,hcap x (hboard x hx)⟩) o (path_of_support _ _ _ _ ho)
  have high := line_sum_moment ε m small hm a b S (filter_subset _ _) hS order hboard
    β hβ hhalf hcap k (2*β) (by linarith) (fun o ho i hi => (hc o ho i hi).2)
  apply le_trans (expect_mono_support T ?_) high
  intro o ho
  have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
  have hb (e : Visit) (he : e ∈ o.history) : e.point ∈ board n := by
    have hh := List.mem_map_of_mem (f := Visit.point) he
    rw [path.history_points] at hh
    exact hboard _ (by simpa [initial] using hh)
  have equal : (Paper.lineTrace P.H a b o.history).S = ∑ i ∈ S, lineTerm P m a b i o.history := by
    rw [←share_sum P a b o.history hb]
    apply sum_congr rfl
    intro i hi
    exact (hc o ho i hi).1.symm
  exact le_of_eq (congrArg (fun z : ℝ => z^k) equal)

end Wavefront.JointScan.Mixed

