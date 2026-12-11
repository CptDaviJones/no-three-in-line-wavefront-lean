import Conjectures.NoThreeInLine.DensityGain.JointScanMixed
import Conjectures.NoThreeInLine.DensityGain.JointScanTests

namespace Wavefront.JointScan.Mixed

open Finset
open Paper (Policy)

abbrev Mask := Point → Point → Bool

/-- Drop factors on the specified support separately for each observable. -/
noncomputable def masked (P : Policy) (mask : Mask) (i : Point) : Coeff := fun h x =>
  if mask i x then 0 else Paper.raw P i h x

theorem masked_bounds (P : Policy) (mask : Mask) (i : Point) (h : List Visit) (x : Point) :
    0 ≤ masked P mask i h x ∧ masked P mask i h x ≤ 1 := by
  simp only [masked,Paper.raw]
  split_ifs <;> first | exact Paper.geom_bounds .. | norm_num

theorem masked_active {P : Policy} {mask : Mask} {v x : Point} {h : List Visit}
    (hn : untilTrial (masked P mask) v h x ≠ 0) :
    tried v h = false ∧ (Paper.ledger P v h).phase = .live ∧
      0 < Paper.geom P.H v h x ∧ mask v x = false := by
  have hh := hn
  unfold untilTrial masked Paper.raw at hh
  split_ifs at hh with ht hm hl <;> try contradiction
  exact ⟨Bool.eq_false_iff.mpr (fun z => ht (Or.inr z)),hl,
    lt_of_le_of_ne (Paper.geom_bounds ..).1 (Ne.symm hh),Bool.eq_false_iff.mpr hm⟩

noncomputable def lineChance (v w : Point) : Fee := fun _ x p => by
  classical exact if Paper.col v w x then p else 0

private theorem charged_increment {n : ℕ} (P : Policy) (mask : Mask) (S take : Finset Point)
    (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n) (onLine : Bool)
    (allow : ∀ x, Paper.col v w x → mask v x = false → mask w x = false → onLine = true)
    (s : State n) (hs : Paper.Coherent P s) (x : Point) (p : ℝ) (hp : 0 ≤ p)
    (d : Decision) (hd : d ≠ .skipped) :
    common S take {v,w} (masked P mask) s.history x p ≤
      Paper.pairIncrement P v w ⟨x,p,d⟩ s.history +
        (if onLine then lineChance v w s.history x p else 0) := by
  classical
  have hline : 0 ≤ (if onLine then lineChance v w s.history x p else 0) := by
    simp only [lineChance]; split_ifs <;> positivity
  have hpair : 0 ≤ Paper.pairIncrement P v w ⟨x,p,d⟩ s.history := by
    simp only [Paper.pairIncrement]; split_ifs <;> positivity
  unfold common
  split
  · exact add_nonneg hpair hline
  split
  next hsub =>
    have hv' := masked_active ((mem_filter.mp (hsub (show v ∈ ({v,w} : Finset Point) by simp))).2)
    have hw' := masked_active ((mem_filter.mp (hsub (show w ∈ ({v,w} : Finset Point) by simp))).2)
    have hvseen : v ∉ s.history.map Visit.point := fun h => hs.traced v hv h hv'.1 hv'.2.1
    have hwseen : w ∉ s.history.map Visit.point := fun h => hs.traced w hw h hw'.1 hw'.2.1
    by_cases hcol : Paper.col v w x
    · simp [allow x hcol hv'.2.2.2 hw'.2.2.2,lineChance,hcol,hpair]
    · simp [Paper.pairIncrement,hd,hcol,hvseen,hwseen,hv'.2.1,hw'.2.1,hv'.2.2.1,hw'.2.2.1,
        hline]
  next => exact add_nonneg hpair hline

/-- Sum of actual jointly active nonzero charges is controlled by the
paper's off-line cancellation test and, only if retained, the chance
accumulated on the joining line. -/
theorem charged_pair {n : ℕ} (P : Policy) (m : Point → ℝ) (small : Paper.Small P m n)
    (mask : Mask) (S take : Finset Point) (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n)
    (onLine : Bool)
    (allow : ∀ x, Paper.col v w x → mask v x = false → mask w x = false → onLine = true)
    (order : List Point) (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    total (common S take {v,w} (masked P mask)) o.history ≤
      Paper.pairTrace P v w o.history + (if onLine then total (lineChance v w) o.history else 0) := by
  classical
  let Invariant := fun s : State n => Paper.Coherent P s ∧
    total (common S take {v,w} (masked P mask)) s.history ≤
      Paper.pairTrace P v w s.history + (if onLine then total (lineChance v w) s.history else 0)
  have init : Invariant (initial n) := by
    refine ⟨⟨rfl,by simp [initial,Paper.valid],by simp [Paper.Traced,initial]⟩,?_⟩
    simp [initial,total,Paper.pairTrace]
  apply (path.invariant init ?_).2
  intro x s s' he hs
  refine ⟨Paper.coherent_step small x s s' he hs.1,?_⟩
  have ht := hs.2
  have step (p : Chance) (d : Decision) (hd : d ≠ .skipped) :=
    charged_increment P mask S take v w hv hw onLine allow s hs.1 x p.val p.property.1 d hd
  cases he with
  | skip he => simpa [Paper.pairTrace,Paper.pairIncrement,total] using ht
  | failure p hr =>
    have H := step p .failure (by decide)
    cases onLine <;> simp only [total,Paper.pairTrace,reduceCtorEq,ite_false,Bool.false_eq_true,
      ite_true,add_zero] at H ht ⊢ <;> linarith
  | success p hr hlegal =>
    have H := step p .success (by decide)
    cases onLine <;> simp only [total,Paper.pairTrace,reduceCtorEq,ite_false,Bool.false_eq_true,
      ite_true,add_zero] at H ht ⊢ <;> linarith



private theorem balance_step {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (v x : Point) (s o : State n) (he : Step (compensatedRule active m raw) x s o)
    (hi : chances v s.history = if tried v s.history then
      stoppedWeight (untilTrial raw v) s.history * m v else 0) :
    chances v o.history = if tried v o.history then
      stoppedWeight (untilTrial raw v) o.history * m v else 0 := by
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped)
      (hp : compensatedRule active m raw s x = some p) :
      chances v (⟨x,p.val,d⟩ :: s.history) = if tried v (⟨x,p.val,d⟩ :: s.history) then
        stoppedWeight (untilTrial raw v) (⟨x,p.val,d⟩ :: s.history) * m v else 0 := by
    obtain ⟨htx,hpw⟩ := compensatedRule_some active m raw hp
    by_cases h : v = x
    · subst v
      have hf := stoppedWeight_freeze (untilTrial raw x) ⟨x,p.val,d⟩ s.history (by simp [untilTrial])
      simp [htx] at hi
      simp only [chances,List.map_cons,List.sum_cons,ite_true,tried,decide_true,
        decide_eq_true hd,Bool.true_and,Bool.true_or,hf]
      change p.val + chances x s.history = _
      rw [hi,add_zero,hpw]
    · change (if v = x then p.val else 0) + chances v s.history = _
      rw [ite_eq_right h,zero_add,hi]
      by_cases ht : tried v s.history = true
      · have hf := stoppedWeight_freeze (untilTrial raw v) ⟨x,p.val,d⟩ s.history (by simp [untilTrial,ht])
        simp [tried,h,ht,hf]
      · simp [tried,h,ht]
  cases he with
  | skip he => simpa [chances,tried,stoppedWeight] using hi
  | failure p hp => exact branch p .failure (by decide) hp
  | success p hp _ => exact branch p .success (by decide) hp

theorem balance_on_path {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (v : Point) (order : List Point) (o : State n)
    (path : Path (compensatedRule active m raw) order (initial n) o) :
    chances v o.history = if tried v o.history then
      stoppedWeight (untilTrial raw v) o.history * m v else 0 :=
  path.invariant (by simp [initial,chances,tried]) (balance_step active m raw v)

/-- Exact pre-trial mass identity for the second paper observable. -/
theorem terminal_chance {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (required take : Finset Point) (v : Point)
    (hr : v ∈ required) (ht : v ∉ take) (hm : m v ≠ 0) (order : List Point) (o : State n)
    (path : Path (compensatedRule active m raw) order (initial n) o) :
    terminalObs required take m raw v o.history = chances v o.history / m v := by
  rw [balance_on_path active m raw v order o path]
  cases h : tried v o.history <;> simp [terminalObs,observable,hr,ht,h,hm]

/-- Every factor is assigned to exactly one of the retained and omitted
subproducts. No division at a saturated line is used in this identity. -/
theorem factor_split (P : Policy) (mask : Mask) (v : Point) (h : List Visit) :
    stoppedWeight (untilTrial (Paper.raw P) v) h =
      stoppedWeight (untilTrial (masked P mask) v) h *
        stoppedWeight (untilTrial (masked P (fun i x => !(mask i x))) v) h := by
  induction h with
  | nil => simp [stoppedWeight]
  | cons e past ih =>
    have eval (c : Point → Coeff) :
        stoppedWeight (untilTrial c v) (e::past) =
           stoppedWeight (untilTrial c v) past * Paper.factor (untilTrial c v past e.point) e := rfl
    simp only [eval,ih]
    by_cases hsel : mask v e.point = true
    · have hL : untilTrial (masked P mask) v past e.point = 0 := by
        simp [untilTrial,masked,hsel]
      have hR : untilTrial (masked P (fun i x => !(mask i x))) v past e.point =
          untilTrial (Paper.raw P) v past e.point := by simp [untilTrial,masked,hsel]
      rw [hL,hR,Paper.factor_zero,mul_one]; ring
    · have hL : untilTrial (masked P mask) v past e.point =
          untilTrial (Paper.raw P) v past e.point := by simp [untilTrial,masked,hsel]
      have hR : untilTrial (masked P (fun i x => !(mask i x))) v past e.point = 0 := by
        simp [untilTrial,masked,hsel]
      rw [hL,hR,Paper.factor_zero,mul_one]; ring

/-- Nonzero terminal trial weight implies all its omitted subproducts are
nonzero. Thus the quotient below is justified even when other paths have
already hit a saturated line. -/
private theorem tried_weight_ne {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (order : List Point) (o : State n)
    (path : Path (Paper.paperRule P m) order (initial n) o) (ht : tried v o.history = true) :
    stoppedWeight (untilTrial (Paper.raw P) v) o.history ≠ 0 := by
  let I := fun s : State n => tried v s.history = true →
    stoppedWeight (untilTrial (Paper.raw P) v) s.history ≠ 0
  have hi : I (initial n) := by simp [I,initial,tried]
  apply path.invariant hi ?_ ht
  intro x s s' he hs
  have child (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p)
      (ht' : tried v (⟨x,p.val,d⟩::s.history) = true) :
      stoppedWeight (untilTrial (Paper.raw P) v) (⟨x,p.val,d⟩::s.history) ≠ 0 := by
    by_cases h : v = x
    · subst v
      have hl : (Paper.ledger P x s.history).phase = .live := by
        classical
        unfold Paper.paperRule compensatedRule probabilityRule at hp
        split at hp
        next h => exact h.1.1.1
        next => contradiction
      rw [stoppedWeight_freeze _ _ _ (by simp [untilTrial]),Paper.weight_eq]
      cases he : s.history with
      | nil => simp [Paper.ledger]
      | cons e past => rw [he] at hl; exact (Paper.live_step hl).2.1
    · have ht0 : tried v s.history = true := by simpa [tried,h] using ht'
      rw [stoppedWeight_freeze _ _ _ (by simp [untilTrial,ht0])]
      exact hs ht0
  cases he with
  | skip h => simpa [I,tried,stoppedWeight] using hs
  | failure p hp => exact child p .failure (by decide) hp
  | success p hp _ => exact child p .success (by decide) hp

theorem terminal_omitted {n : ℕ} (P : Policy) (m : Point → ℝ) (mask : Mask)
    (required take : Finset Point) (v : Point) (hr : v ∈ required) (ht : v ∉ take)
    (hm : m v ≠ 0) (order : List Point) (o : State n)
    (path : Path (Paper.paperRule P m) order (initial n) o) :
    terminalObs required take m (masked P mask) v o.history =
      chances v o.history / (m v * stoppedWeight
        (untilTrial (masked P (fun i x => !(mask i x))) v) o.history) := by
  rw [balance_on_path (Paper.enabled P m) m (Paper.raw P) v order o path]
  cases h : tried v o.history with
  | false => simp [terminalObs,hr,h]
  | true =>
    have hsplit := factor_split P mask v o.history
    have hn := tried_weight_ne P m v order o path h
    rw [hsplit,mul_ne_zero_iff] at hn
    simp only [terminalObs,observable,ht,h,false_and,and_false,ite_false,
      Bool.true_eq_false,ite_true]
    rw [eq_div_iff (mul_ne_zero hm hn.2),hsplit]
    ring

end Wavefront.JointScan.Mixed


