import Conjectures.NoThreeInLine.DensityGain.JointScanGeometry

namespace Wavefront.JointScan.Mixed

open Finset
open Wavefront.Sweep (factor)

def Good (past : List Visit) : Prop :=
  ∀ e ∈ past, 0 ≤ e.chance ∧ e.chance ≤ 1 / 2

theorem good_cons {past : List Visit} (hg : Good past) (e : Visit)
    (he : 0 ≤ e.chance ∧ e.chance ≤ 1 / 2) : Good (e :: past) := by
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · exact he
  · exact hg _ hf

abbrev Fee := List Visit → Point → ℝ → ℝ

noncomputable def total (fee : Fee) : List Visit → ℝ
  | [] => 0
  | v :: past => total fee past + if v.result = .skipped then 0 else fee past v.point v.chance

/-- Discount by the fees incurred on this history, charging a trial before
its outcome is revealed. All future costs may depend on the actual outcome. -/
theorem discounted_scan {n : ℕ} (rule : Rule n) (Y : List Visit → ℝ) (fee : Fee)
    (hp : ∀ s x p, rule s x = some p → p.val ≤ 1/2)
    (hskip : ∀ h x, Good h → Y (⟨x,0,.skipped⟩ :: h) ≤ Y h)
    (hstep : ∀ (s : State n) x p, Good s.history → rule s x = some p →
      (1-p.val)*Y (⟨x,p.val,.failure⟩ :: s.history) +
        p.val*Y (⟨x,p.val,.success⟩ :: s.history) ≤
          Y s.history * Real.exp (fee s.history x p.val))
    (order : List Point) (s : State n) (hs : Good s.history) :
    (scan rule order s).expect (fun o => Y o.history * Real.exp (- total fee o.history)) ≤
      Y s.history * Real.exp (-total fee s.history) := by
  classical
  induction order generalizing s with
  | nil => exact le_rfl
  | cons x tail ih =>
    have hk := (ih {s with history := ⟨x,0,.skipped⟩ :: s.history}
      (good_cons hs _ (by norm_num))).trans
      (show Y (⟨x,0,.skipped⟩ :: s.history) * Real.exp (-total fee (⟨x,0,.skipped⟩ :: s.history))
          ≤ Y s.history * Real.exp (-total fee s.history) by
        simpa [total] using mul_le_mul_of_nonneg_right (hskip _ x hs) (Real.exp_pos _).le)
    rw [scan]
    split
    next hx =>
      cases hr : rule s x with
      | none => exact hk
      | some p =>
        have hg (d : Decision) := good_cons hs (⟨x,p.val,d⟩ : Visit) ⟨p.property.1,hp s x p hr⟩
        have h0 := ih {s with history := ⟨x,p.val,.failure⟩ :: s.history} (hg .failure)
        have h1 := ih ⟨⟨x,p.val,.success⟩ :: s.history,insert x s.sites,hx.2⟩ (hg .success)
        refine (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr p.property.2))
          (mul_le_mul_of_nonneg_left h1 p.property.1)).trans ?_
        simp only [total,reduceCtorEq,ite_false]
        rw [← mul_assoc, ← mul_assoc, ← add_mul]
        apply (mul_le_mul_of_nonneg_right (hstep s x p hs hr) (Real.exp_pos _).le).trans_eq
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
    next => exact hk

theorem expect_mono_support {A : Type} [DecidableEq A] (T : Tree A) {f g : A → ℝ}
    (h : ∀ o ∈ T.support id, f o ≤ g o) : T.expect f ≤ T.expect g := by
  induction T with
  | leaf s => exact h s (mem_singleton_self _)
  | trial p l r hl hr =>
    exact add_le_add (mul_le_mul_of_nonneg_left (hl fun o ho => h o (mem_union_left _ ho))
      (sub_nonneg.mpr p.property.2))
      (mul_le_mul_of_nonneg_left (hr fun o ho => h o (mem_union_right _ ho)) p.property.1)

theorem good_leaves {n : ℕ} (rule : Rule n)
    (hp : ∀ s x p, rule s x = some p → p.val ≤ 1/2)
    [DecidableEq (State n)] (order : List Point) (s : State n) (hs : Good s.history) :
    ∀ o ∈ (scan rule order s).support id,
      Good o.history := by
  classical
  induction order generalizing s with
  | nil => simpa [scan, Tree.support] using hs
  | cons x tail ih =>
    rw [scan]
    split
    next hx =>
      cases hr : rule s x with
      | none => exact ih _ (good_cons hs _ (by norm_num))
      | some p =>
        intro o ho
        rcases mem_union.mp ho with ho|ho
        · exact ih _ (good_cons hs _ ⟨p.property.1,hp s x p hr⟩) o ho
        · exact ih _ (good_cons hs _ ⟨p.property.1,hp s x p hr⟩) o ho
    next => exact ih _ (good_cons hs _ (by norm_num))

noncomputable def observable (take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (i : Point) (h : List Visit) : ℝ :=
  if i ∈ take ∧ tried i h = true then
    if i ∈ Paper.selected h then 1/m i else 0
  else stoppedWeight (untilTrial a i) h

noncomputable def value (S take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (h : List Visit) : ℝ := ∏ i ∈ S, observable take m a i h

theorem until_bounds {a : Point → Coeff}
    (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1) (i x : Point) (h : List Visit) :
    0 ≤ untilTrial a i h x ∧ untilTrial a i h x ≤ 1 := by
  unfold untilTrial
  split
  · norm_num
  · exact ha _ _ _

theorem factor_bounds {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (hc : 0 ≤ c ∧ c ≤ 1) :
    0 ≤ factor p c 0 ∧ 0 ≤ factor p c 1 ∧ factor p c 1 ≤ 1 := by
  have hd : 0 < 1 - c*p := by nlinarith [mul_le_mul_of_nonneg_right hc.2 hp]
  refine ⟨div_nonneg (by simp) hd.le,div_nonneg (by simpa using sub_nonneg.mpr hc.2) hd.le,?_⟩
  apply (div_le_iff₀ hd).mpr
  nlinarith [mul_nonneg hc.1 (show 0 ≤ 1-p by linarith)]

theorem weight_nonneg {a : Point → Coeff} (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (i : Point) (h : List Visit) (hg : Good h) : 0 ≤ stoppedWeight (untilTrial a i) h := by
  induction h with
  | nil => exact zero_le_one
  | cons e h ih =>
    have he := hg e (List.mem_cons_self ..)
    have hf := factor_bounds he.1 he.2 (until_bounds ha i e.point h)
    apply mul_nonneg (ih fun f hf => hg f (List.mem_cons_of_mem _ hf))
    cases hd : e.result
    · exact zero_le_one
    · simpa [factor] using hf.1
    · simpa [factor] using hf.2.1

theorem obs_nonneg (take : Finset Point) {m : Point → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a : Point → Coeff} (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (i : Point) (h : List Visit) (hg : Good h) : 0 ≤ observable take m a i h := by
  simp only [observable]
  split
  · split
    · exact div_nonneg zero_le_one (hm i)
    · exact le_rfl
  · exact weight_nonneg ha i h hg

theorem obs_skip (take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (i x : Point) (h : List Visit) :
    observable take m a i (⟨x,0,.skipped⟩::h) = observable take m a i h := by
  simp [observable,tried,Paper.selected,stoppedWeight]

private theorem ordinary (take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (i x : Point) (h : List Visit) (p : ℝ) (hi : ¬ (i ∈ take ∧ i = x)) (d : Decision)
    (hd : d ≠ .skipped) :
    observable take m a i (⟨x,p,d⟩::h) =
      observable take m a i h * factor p (untilTrial a i h x) (if d = .success then 1 else 0) := by
  by_cases hit : i ∈ take
  · have hix : i ≠ x := fun he => hi ⟨hit,he⟩
    by_cases ht : tried i h = true
    · cases d <;> simp_all [observable,tried,Paper.selected,untilTrial,factor]
    · cases d <;> simp_all [observable,tried,stoppedWeight,factor]
  · cases d <;> simp_all [observable,stoppedWeight,factor]

noncomputable def affected (S : Finset Point) (a : Point → Coeff)
    (h : List Visit) (x : Point) : Finset Point := by
  classical exact S.filter (fun i => untilTrial a i h x ≠ 0)

noncomputable def fee (S take : Finset Point) (a : Point → Coeff) : Fee := fun h x p =>
  if x ∈ S ∩ take then 0 else 4*p*((affected S a h x).card.choose 2 : ℝ)



private theorem shared_finset (S : Finset Point) (c : Point → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) :
    (1-p)*(∏ i ∈ S, factor p (c i) 0) + p*(∏ i ∈ S, factor p (c i) 1) ≤
      Real.exp (4*p*((S.filter (fun i => c i ≠ 0)).card.choose 2 : ℝ)) := by
  classical
  let A := S.filter (fun i => c i ≠ 0)
  let e := A.equivFin.symm
  have he (X : ℝ) :
      (∏ i : Fin A.card, factor p (c (e i)) X) = ∏ i ∈ S, factor p (c i) X := by
    calc
      _ = ∏ i : A, factor p (c i) X := e.prod_comp _
      _ = ∏ i ∈ A, factor p (c i) X := prod_coe_sort A (fun i : Point => factor p (c i) X)
      _ = _ := by
        apply prod_subset (filter_subset _ _)
        intro i hi hin
        have hci : c i = 0 := by simpa [A,hi] using hin
        simp [hci,factor]
  simpa only [he] using Wavefront.Sweep.shared_trial (fun i : Fin A.card => c (e i))
    hp hp' (fun i => hc _)

private theorem ordinary_product (S take : Finset Point) (m : Point → ℝ) (a : Point → Coeff)
    (x : Point) (h : List Visit) (p : ℝ) (hh : x ∉ S ∩ take) (d : Decision)
    (hd : d ≠ .skipped) :
    value S take m a (⟨x,p,d⟩ :: h) =
      value S take m a h * ∏ i ∈ S,
        factor p (untilTrial a i h x) (if d = .success then 1 else 0) := by
  unfold value
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  apply ordinary _ _ _ _ _ _ _ _ _ hd
  rintro ⟨hit,rfl⟩
  exact hh (mem_inter.mpr ⟨hi,hit⟩)

theorem conditional {n : ℕ} (active : State n → Point → Prop) (S take : Finset Point)
    (m : Point → ℝ) (raw a : Point → Coeff) (hm : ∀ i, 0 ≤ m i)
    (hpos : ∀ i ∈ take, 0 < m i) (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (same : ∀ i ∈ take, ∀ h x, a i h x = raw i h x)
    (s : State n) (x : Point) (p : Chance) (hg : Good s.history)
    (hr : compensatedRule active m raw s x = some p) (hp : p.val ≤ 1/2) :
    (1-p.val)*value S take m a (⟨x,p.val,.failure⟩ :: s.history) +
        p.val*value S take m a (⟨x,p.val,.success⟩ :: s.history) ≤
      value S take m a s.history * Real.exp (fee S take a s.history x p.val) := by
  classical
  have hn (U : Finset Point) : 0 ≤ value U take m a s.history :=
    prod_nonneg fun i _ => obs_nonneg take hm ha i _ hg
  by_cases hx : x ∈ S ∩ take
  · obtain ⟨hxS,hxt⟩ := mem_inter.mp hx
    obtain ⟨ht,hpW⟩ := compensatedRule_some active m raw hr
    have hbefore : x ∉ Paper.selected s.history := fun h =>
      (by simpa [ht] using Paper.tried_of_mem_selected h : False)
    have hraw : untilTrial a x = untilTrial raw x := by
      funext h y
      simp only [untilTrial,same x hxt]
    have hown : p.val * (1/m x) = observable take m a x s.history := by
      simp [observable,ht,hraw,hpW,(hpos x hxt).ne']
    have hfail : observable take m a x (⟨x,p.val,.failure⟩ :: s.history) = 0 := by
      simp [observable,tried,Paper.selected,hxt,hbefore]
    have hpass : observable take m a x (⟨x,p.val,.success⟩ :: s.history) = 1/m x := by
      simp [observable,tried,Paper.selected,hxt]
    have hsplit (h : List Visit) : value S take m a h =
        value (S.erase x) take m a h * observable take m a x h :=
      (prod_erase_mul _ _ hxS).symm
    rw [hsplit _,hsplit _,hsplit _,hfail,hpass, mul_zero,mul_zero,zero_add]
    simp only [fee,hx,ite_true,Real.exp_zero,mul_one]
    rw [ordinary_product _ _ _ _ _ _ _ (by simp) _ (by decide)]
    simp only [ite_true, ← hown]
    have hprod : (∏ i ∈ S.erase x, factor p.val (untilTrial a i s.history x) 1) ≤ 1 :=
      prod_le_one₀ (fun i _ => (factor_bounds p.property.1 hp (until_bounds ha i x _)).2.1)
        (fun i _ => (factor_bounds p.property.1 hp (until_bounds ha i x _)).2.2)
    calc
      _ = (value (S.erase x) take m a s.history * (p.val * (1/m x))) *
          (∏ i ∈ S.erase x, factor p.val (untilTrial a i s.history x) 1) := by ring
      _ ≤ _ := mul_le_of_le_one_right
        (mul_nonneg (hn _) (mul_nonneg p.property.1 (div_nonneg zero_le_one (hm _)))) hprod
  · rw [ordinary_product _ _ _ _ _ _ _ hx _ (by decide),
        ordinary_product _ _ _ _ _ _ _ hx _ (by decide)]
    simp only [reduceCtorEq,ite_false,ite_true,fee,hx]
    have hb := shared_finset S (fun i => untilTrial a i s.history x) p.val p.property.1 hp
      (fun i => until_bounds ha i x _)
    change _ ≤ value S take m a s.history * Real.exp _
    apply le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (hn S))
    ring



/-- Per-pair history charge. Each pair is charged only on those actual
trials when both of its coefficients are nonzero and the current site
is not itself being used as a selection observable. -/
noncomputable def common (S take pair : Finset Point) (a : Point → Coeff) : Fee := fun h x p =>
  if x ∈ S ∩ take then 0 else if pair ⊆ affected S a h x then p else 0

theorem fee_eq_pairs (S take : Finset Point) (a : Point → Coeff)
    (h : List Visit) (x : Point) (p : ℝ) :
    fee S take a h x p = 4 * ∑ pair ∈ S.powersetCard 2, common S take pair a h x p := by
  classical
  by_cases hx : x ∈ S ∩ take
  · simp [fee,common,hx]
  · let A := affected S a h x
    have hAS : A ⊆ S := filter_subset _ _
    have he : (S.powersetCard 2).filter (fun u => u ⊆ A) = A.powersetCard 2 := by
      ext u
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hAS,h.2⟩,h.1⟩⟩
    simp only [fee,common,hx,ite_false]
    change 4*p*(A.card.choose 2 : ℝ) =
      4 * ∑ u ∈ S.powersetCard 2, if u ⊆ A then p else 0
    rw [← sum_filter,he,sum_const,card_powersetCard,nsmul_eq_mul]
    ring

theorem total_eq_pairs (S take : Finset Point) (a : Point → Coeff) (h : List Visit) :
    total (fee S take a) h =
      4 * ∑ pair ∈ S.powersetCard 2, total (common S take pair a) h := by
  induction h with
  | nil => simp [total]
  | cons e h ih =>
    by_cases hd : e.result = .skipped
    · simpa only [total,hd,ite_true,add_zero] using ih
    · simp only [total,hd,ite_false,ih,fee_eq_pairs,sum_add_distrib,mul_add]

/-- At terminal time a requested normalized probability or indicator is
zero on paths where the site did not undergo a trial. The other weights
can be retained even on those paths (e.g. the paper's Z). -/
noncomputable def terminalObs (required take : Finset Point) (m : Point → ℝ)
    (a : Point → Coeff) (i : Point) (h : List Visit) : ℝ :=
  if i ∈ required ∪ take ∧ tried i h = false then 0 else observable take m a i h

noncomputable def terminal (S required take : Finset Point) (m : Point → ℝ)
    (a : Point → Coeff) (h : List Visit) : ℝ := ∏ i ∈ S, terminalObs required take m a i h

theorem terminal_selection (required take : Finset Point) (m : Point → ℝ)
    (a : Point → Coeff) (i : Point) (hi : i ∈ take) (h : List Visit) :
    terminalObs required take m a i h = if i ∈ Paper.selected h then 1/m i else 0 := by
  by_cases ht : tried i h = true
  · simp [terminalObs,observable,ht,hi]
  · have hs : i ∉ Paper.selected h := fun h => ht (Paper.tried_of_mem_selected h)
    simp_all [terminalObs]

theorem terminal_bounds (S required take : Finset Point) {m : Point → ℝ} (hm : ∀ i, 0 ≤ m i)
    {a : Point → Coeff} (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1) (h : List Visit)
    (hg : Good h) : 0 ≤ terminal S required take m a h ∧
        terminal S required take m a h ≤ value S take m a h := by
  have hh (i : Point) : 0 ≤ terminalObs required take m a i h ∧
      terminalObs required take m a i h ≤ observable take m a i h := by
    unfold terminalObs
    split <;> simp [obs_nonneg take hm ha i h hg]
  exact ⟨prod_nonneg fun i _ => (hh i).1,prod_le_prod₀ (fun i _ => (hh i).1)
    (fun i _ => (hh i).2)⟩

/-- Lemma 3 on one joint tree: arbitrary simultaneous mixtures of stopped
factors, line-deleted factors, and actual selected-point indicators divided
by their site mass. Budgets may vary with the pair and are tested on actual
terminal histories of this one scan. -/
theorem moment {n : ℕ} [DecidableEq (State n)] (active : State n → Point → Prop)
    (S required take : Finset Point) (m : Point → ℝ) (raw a : Point → Coeff)
    (hm : ∀ i, 0 ≤ m i) (hpos : ∀ i ∈ take, 0 < m i)
    (ha : ∀ i h x, 0 ≤ a i h x ∧ a i h x ≤ 1)
    (same : ∀ i ∈ take, ∀ h x, a i h x = raw i h x)
    (hp : ∀ s x p, compensatedRule active m raw s x = some p → p.val ≤ 1/2)
    (order : List Point) (budget : Finset Point → ℝ)
    (hc : ∀ o ∈ (scan (compensatedRule active m raw) order (initial n)).support id,
      ∀ pair ∈ S.powersetCard 2, total (common S take pair a) o.history ≤ budget pair) :
    (scan (compensatedRule active m raw) order (initial n)).expect
      (fun o => terminal S required take m a o.history) ≤
        Real.exp (4 * ∑ pair ∈ S.powersetCard 2, budget pair) := by
  classical
  let T := scan (compensatedRule active m raw) order (initial n)
  let Y := value S take m a
  let cost := total (fee S take a)
  let B := 4 * ∑ pair ∈ S.powersetCard 2, budget pair
  have hinit : Good (initial n).history := by simp [Good,initial]
  have hdisc : T.expect (fun o => Y o.history * Real.exp (-cost o.history)) ≤ 1 := by
    apply (discounted_scan _ Y (fee S take a) hp ?_ ?_ order (initial n) hinit).trans_eq
    · simp [Y,value,observable,tried,initial,stoppedWeight,total]
    · intro h x _
      simp [Y,value,obs_skip]
    · intro s x p hg hr
      exact conditional active S take m raw a hm hpos ha same s x p hg hr (hp s x p hr)
  calc
    _ ≤ T.expect (fun o => (Y o.history * Real.exp (-cost o.history)) * Real.exp B) := by
      apply expect_mono_support
      intro o ho
      have hg := good_leaves _ hp order (initial n) hinit o ho
      have ht := terminal_bounds S required take hm ha _ hg
      have hY := ht.1.trans ht.2
      have hcost : cost o.history ≤ B := by
        dsimp only [cost,B]
        rw [total_eq_pairs]
        exact mul_le_mul_of_nonneg_left (sum_le_sum (hc o ho)) (by norm_num)
      rw [mul_assoc, ← Real.exp_add]
      exact ht.2.trans (le_mul_of_one_le_right hY (Real.one_le_exp (by linarith)))
    _ = T.expect (fun o => Y o.history * Real.exp (-cost o.history)) * Real.exp B :=
      T.expect_scale _ _
    _ ≤ _ := by simpa [B] using mul_le_mul_of_nonneg_right hdisc (Real.exp_pos B).le

/-- Markov bound on any event where the selected joint product reaches t. -/
theorem probability_le {A : Type} [DecidableEq A] (T : Tree A)
    (E : A → Prop) [DecidablePred E] (Y : A → ℝ) {t K : ℝ} (ht : 0 < t)
    (hn : ∀ o ∈ T.support id, 0 ≤ Y o)
    (hE : ∀ o ∈ T.support id, E o → t ≤ Y o) (hmean : T.expect Y ≤ K) :
    T.expect (fun o => if E o then (1:ℝ) else 0) ≤ K/t := by
  apply (le_div_iff₀ ht).mpr
  rw [← Tree.expect_scale]
  apply le_trans (expect_mono_support T ?_) hmean
  intro o ho
  by_cases he : E o
  · simpa [he] using hE o ho he
  · simpa [he] using hn o ho

end Wavefront.JointScan.Mixed

