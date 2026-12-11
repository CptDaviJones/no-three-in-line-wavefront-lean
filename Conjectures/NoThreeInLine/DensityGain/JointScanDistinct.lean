import Conjectures.NoThreeInLine.DensityGain.JointScanWitnessGroups

namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

def SiteSet (l : List Tag) := (ids l).toFinset
def Taken (l : List Tag) := ((l.filter Tag.pick).map Tag.site).toFinset

theorem taken_iff {l : List Tag} (hd : (ids l).Nodup) {t : Tag} (ht : t ∈ l) :
    t.site ∈ Taken l ↔ t.pick = true := by
  simp only [Taken,List.mem_toFinset,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨u,⟨hu,hu'⟩,he⟩
    have hu'' := List.inj_on_of_nodup_map hd hu ht he
    simpa [hu''] using hu'
  · exact fun h => ⟨t,⟨ht,h⟩,rfl⟩

theorem eval_sites (l : List Tag) (f : Point → ℝ) (hd : (ids l).Nodup) :
    eval (fun t => f t.site) l = ∏ i ∈ SiteSet l, f i := by
  induction l with
  | nil => simp [eval,SiteSet,ids]
  | cons t ts ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp hd
    have hh : t.site ∉ SiteSet ts := by exact fun h => hn (List.mem_toFinset.mp h)
    simp only [eval, ih hd,show SiteSet (t::ts)=insert t.site (SiteSet ts) from (by simp [SiteSet,ids]),prod_insert hh]

theorem eval_congr (l : List Tag) (f g : Tag → ℝ) (he : ∀ t ∈ l, f t = g t) :
    eval f l = eval g l := by
  induction l with
  | nil => rfl
  | cons t ts ih =>
    rw [eval,eval,he t (List.mem_cons_self ..),ih (fun u hu => he u (List.mem_cons_of_mem _ hu))]

theorem eval_mul (l : List Tag) (f g : Tag → ℝ) :
    eval (fun t => f t*g t) l = eval f l * eval g l := by
  induction l with
  | nil => simp [eval]
  | cons t ts ih => simp only [eval,ih]; ring

/-- Uniform fixed-order mixed moment for any ordered list of distinct
trial probabilities and selected-site indicators on the actual scan. -/
private theorem distinct_positive {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n) (hnd : (ids l).Nodup) (K : ℕ) (hk : l.length ≤ K)
    (hpos : ∀ t ∈ l, 0 < m t.site) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => eval (amplitude o.history) l) ≤
        Real.exp (4*(K.choose 2:ℝ)*(2+6/δ)) * eval (fun t => m t.site) l := by
  classical
  let P := Paper.criterion n ε m
  let U := SiteSet l
  let V := Taken l
  let T := scan (Paper.paperRule P m) order (initial n)
  have hU : U ⊆ board n := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact hl t ht
  have hVU : V ⊆ U := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mp ht).1)
  have noMask : masked P (fun _ _ => false) = Paper.raw P := by
    funext i h x; simp [masked]
  have cor := finite_lemma_three ε m small hm U U V hU (fun i hi => by
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hVU hi))
      exact hpos t ht)
    (fun _ _ => false) (by simp) order hb β δ hβ hd hcap
    (fun v hv w hw => hC v (hU hv) w (hU hw))
    (fun v hv w hw => short v (hU hv) w (hU hw)) (fun v hv w hw => long v (hU hv) w (hU hw))
  have top : T.expect (fun o => terminal U U V m (Paper.raw P) o.history) ≤
      Real.exp (4*(K.choose 2:ℝ)*(2+6/δ)) := by
    rw [←noMask]
    apply cor.trans (Real.exp_le_exp.mpr ?_)
    have each (z : Finset Point) (hz : z ∈ U.powersetCard 2) :
        (n:ℝ)^(-ε/2)+β + (if paysLine (fun _ _ => false) z then
          (2/δ)*(joinMass n m z+1/Real.log n+2*β) else 0) ≤ 2+6/δ := by
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hz
      obtain ⟨v,w,hn,rfl⟩ := card_eq_two.mp card
      have hv : v ∈ board n := hU (sub (by simp))
      have hw : w ∈ board n := hU (sub (by simp))
      have hmass : Paper.lineMass n m v w+1/Real.log n ≤ 2 := by
        by_cases h : Paper.lineHeight v w ≤ 3
        · linarith [short v hv w hw hn h]
        · linarith [long v hv w hw hn (by omega)]
      rw [joinMass_pair n m hn]
      have hnon : 0 ≤ 2/δ := by positivity
      have hle := mul_le_mul_of_nonneg_left (show Paper.lineMass n m v w+1/Real.log n+2*β ≤ 3 by
        linarith [hβ.2]) hnon
      have heq : 2/δ*3 = 6/δ := by ring
      rw [heq] at hle
      split <;> linarith [hβ.2,show 0 ≤ 6/δ by positivity]
    have hsum := sum_le_sum each
    have hcard : U.card = l.length := by
      show (ids l).toFinset.card = l.length
      rw [List.toFinset_card_of_nodup hnd]; exact List.length_map _
    have hchoose : (U.card.choose 2:ℝ) ≤ K.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 (hcard ▸ hk)
    simp only [sum_const,card_powersetCard,nsmul_eq_mul] at hsum
    have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hchoose (by positivity))
    linarith

  have hW : 0 ≤ eval (fun t => m t.site) l := by
    rw [eval_sites _ m hnd]
    exact prod_nonneg fun i _ => hm i
  calc
    _ ≤ T.expect (fun o => terminal U U V m (Paper.raw P) o.history * eval (fun t => m t.site) l) := by
      apply expect_mono_support
      intro o ho
      have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
      apply le_of_eq
      let F := fun i => terminalObs U V m (Paper.raw P) i o.history
      have hF (t : Tag) (ht : t ∈ l) : amplitude o.history t = F t.site * m t.site := by
        have hmem : t.site ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem ht)
        have hiff := taken_iff hnd ht
        have hmne := (hpos t ht).ne'
        cases hp : t.pick
        · have hv : t.site ∉ V := fun hh => (by simpa [hp] using hiff.mp hh : False)
          simp [amplitude,hp,F,terminal_chance (Paper.enabled P m) m (Paper.raw P) U V t.site
            hmem hv hmne order o path,hmne]
        · have hv : t.site ∈ V := hiff.mpr hp
          simp [amplitude,hp,F,terminal_selection U V m (Paper.raw P) t.site hv,ite_mul,hmne]
      rw [eval_congr _ _ _ hF,eval_mul,eval_sites _ F hnd]
      rfl
    _ = T.expect (fun o => terminal U U V m (Paper.raw P) o.history) * eval (fun t => m t.site) l :=
      T.expect_scale _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right top hW




theorem eval_zero {l : List Tag} (f : Tag → ℝ) {t : Tag} (ht : t ∈ l) (hz : f t = 0) :
    eval f l = 0 := by
  induction l with
  | nil => simp at ht
  | cons u us ih =>
    rcases List.mem_cons.mp ht with rfl|ht
    · simp [eval,hz]
    · simp [eval,ih ht]

/-- Zero-probability branches of the ordinary combinatorial support may
have nonzero terminal values. A null indicator still annihilates all
payoffs supported where it equals one. -/
theorem null_payoff {A : Type} [DecidableEq A] (T : Tree A) (f g : A → ℝ)
    (hn : ∀ o, 0 ≤ f o) (hf : T.expect f = 0)
    (hz : ∀ o ∈ T.support id, f o = 0 → g o = 0) : T.expect g = 0 := by
  induction T with
  | leaf s => exact hz s (mem_singleton_self _) hf
  | trial p l r hl hr =>
    have hL := l.expect_nonneg hn
    have hR := r.expect_nonneg hn
    have hcoef := sub_nonneg.mpr p.property.2
    have H := (add_eq_zero_iff_of_nonneg (mul_nonneg hcoef hL) (mul_nonneg p.property.1 hR)).mp hf
    have left : (1-p.val)*l.expect g = 0 := by
      rcases mul_eq_zero.mp H.1 with h|h
      · simp [h]
      · simp [hl h (fun o ho => hz o (mem_union_left _ ho))]
    have right : p.val*r.expect g = 0 := by
      rcases mul_eq_zero.mp H.2 with h|h
      · simp [h]
      · simp [hr h (fun o ho => hz o (mem_union_right _ ho))]
    simp only [Tree.expect,left,right,add_zero]

/-- Uniform fixed-degree bound, including the zero entries of the
actual 6 by 6 profile. Selection on a zero-mass trial has null law. -/
theorem distinct_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (l : List Tag) (hl : ∀ t ∈ l, t.site ∈ board n) (hnd : (ids l).Nodup) (K : ℕ) (hk : l.length ≤ K) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => eval (amplitude o.history) l) ≤
        Real.exp (4*(K.choose 2:ℝ)*(2+6/δ)) * eval (fun t => m t.site) l := by
  classical
  by_cases hp : ∀ t ∈ l, 0 < m t.site
  · exact distinct_positive ε m small hm order hb β δ hβ hd hcap tol hC short long l hl hnd K hk hp
  push Not at hp
  obtain ⟨t,ht,hz⟩ := hp
  have hm0 := le_antisymm hz (hm t.site)
  rw [eval_zero _ ht hm0,mul_zero]
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let f := fun o : State n => if t.site ∈ o.sites then (1:ℝ) else 0
  have hmean : T.expect f = 0 := by
    change (scan (Paper.paperRule P m) order (initial n)).expect
      (fun o => if t.site ∈ o.sites then 1 else 0) = 0
    rw [←marginal_as_expect]
    change marginal (boardLaw (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order) t.site = _
    rw [compensated_marginal]
    simp [hm0,Tree.expect_const]
  apply le_of_eq (null_payoff T f _ (fun o => by simp [f]; split <;> norm_num) hmean ?_)
  intro o ho hz
  have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
  have hnot : t.site ∉ o.sites := by simpa [f] using hz
  have hns : t.site ∉ Paper.selected o.history :=
    fun h => hnot ((Paper.terminal_coherent P m small order o path).selected_eq ▸ h)
  apply eval_zero _ ht
  have hc := balance_on_path (Paper.enabled P m) m (Paper.raw P) t.site order o path
  simp [hm0] at hc
  simp [amplitude,hns,hc]

end Wavefront.JointScan.Mixed.Groups


