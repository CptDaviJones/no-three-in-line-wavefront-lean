import Conjectures.NoThreeInLine.DensityGain.JointScanLineSpending

namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

/-- Sum of X_j p_i over earlier j<i<v on the same line through v.
The history is in reverse chronological order. -/
noncomputable def pairRiskCharge (v : Point) : Mixed.Fee := fun past x p =>
  if x ≠ v ∧ v ∉ past.map Visit.point then p * (occupation v x past : ℝ) else 0

noncomputable def riskAt (v : Point) (past : List Visit) : ℝ :=
  Mixed.total (pairRiskCharge v) past

noncomputable def shortCharge (H : ℕ) (v : Point) : Mixed.Fee := fun _ x p =>
  if x ≠ v ∧ lineHeight v x ≤ H then p else 0

noncomputable def shortAt (H : ℕ) (v : Point) (past : List Visit) : ℝ :=
  Mixed.total (shortCharge H v) past

private theorem single_upper (b : ℝ) (e : Visit) (β : ℝ) (hb : 0 ≤ b ∧ b ≤ 1)
    (hp : 0 ≤ e.chance ∧ e.chance ≤ β) (hβ : β < 1) :
    factor b e ≤ Real.exp (e.chance/(1-β)) := by
  have hp1 : 0 < 1-e.chance := by linarith [hp.2]
  have hh := mul_le_mul_of_nonneg_right hb.2 hp.1
  have hd : 0 < 1-b*e.chance := by linarith
  have hdiv : 1/(1-b*e.chance) ≤ (1:ℝ)/(1-e.chance) := by
    apply div_le_div_of_nonneg_left zero_le_one hp1; linarith
  have hf : factor b e ≤ 1/(1-e.chance) := by
    cases he : e.result with
    | skipped => simp only [factor,he]; apply (le_div_iff₀ hp1).mpr; linarith [hp.1]
    | failure => exact (show factor b e ≤ _ from by simpa [factor,he] using hdiv)
    | success =>
      apply le_trans _ hdiv
      simp only [factor,he]
      exact div_le_div_of_nonneg_right (by linarith [hb.1]) hd.le
  have heq : 1/(1-e.chance) = e.chance/(1-e.chance)+1 := by field_simp;ring
  have hm := div_le_div_of_nonneg_left hp.1 (sub_pos.mpr hβ) (by linarith [hp.2] : 1-β ≤ 1-e.chance)
  exact hf.trans (heq.le.trans ((add_le_add hm (le_refl 1)).trans (Real.add_one_le_exp _)))

private theorem update_upper {n : ℕ} (P : Policy) (v x : Point) (s : State n)
    (hco : Coherent P s) (hv : v ∈ board n) (p β : ℝ) (hp : 0 ≤ p ∧ p ≤ β) (hβ : β < 1)
    (d : Decision) :
    factor (coef P v s.history x (ledger P v s.history).phase) ⟨x,p,d⟩ ≤
      Real.exp ((shortCharge P.H v s.history x p + pairRiskCharge v s.history x p)/(1-β)) := by
  let b := coef P v s.history x (ledger P v s.history).phase
  have hshort : 0 ≤ shortCharge P.H v s.history x p := by
    unfold shortCharge;split_ifs <;> first | exact hp.1 | exact le_rfl
  have hlong : 0 ≤ pairRiskCharge v s.history x p := by
    unfold pairRiskCharge;split_ifs <;> first | exact mul_nonneg hp.1 (Nat.cast_nonneg _) | exact le_rfl
  by_cases hb : b = 0
  · change factor b _ ≤ _
    rw [hb,factor_zero]
    apply Real.one_le_exp; exact div_nonneg (add_nonneg hshort hlong) (sub_pos.mpr hβ).le
  · have hbn := hb
    dsimp only [b,coef] at hbn
    split_ifs at hbn with hguard hlive <;> try contradiction
    obtain ⟨hx,ht⟩ := not_or.mp hguard
    have hfuture : v ∉ s.history.map Visit.point :=
      fun z => hco.traced v hv z (Bool.eq_false_iff.mpr ht) hlive
    have hc : p ≤ shortCharge P.H v s.history x p + pairRiskCharge v s.history x p := by
      by_cases sh : lineHeight v x ≤ P.H
      · rw [shortCharge,ite_eq_left ⟨hx,sh⟩]
        exact le_add_of_nonneg_right hlong
      · have ho : occupied v x s.history := by
          by_contra hn
          simp [geom,hn,sh] at hbn
        have hn : 0 < occupation v x s.history := by
          obtain ⟨y,hy,hy'⟩ := ho
          exact Finset.card_pos.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,hy'⟩⟩
        have hi : p ≤ p*(occupation v x s.history : ℝ) :=
          le_mul_of_one_le_right hp.1 (by exact_mod_cast hn)
        rw [pairRiskCharge,ite_eq_left ⟨hx,hfuture⟩]
        linarith
    exact (single_upper b ⟨x,p,d⟩ β (coef_bounds ..) hp hβ).trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hc (sub_pos.mpr hβ).le))

/-- Pathwise inflation of the real escrowed weight with leading constant
1/(1-β), uniformly including a threshold-crossing trial. -/
theorem weight_le_risk {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (hv : v ∈ board n) (β : ℝ) (hβ : β < 1) (hsmall : Small P m n)
    (hm : ∀ x ∈ board n, m x*P.limit ≤ β) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (o : State n) (path : Path (paperRule P m) order (initial n) o) :
    (ledger P v o.history).weight ≤ Real.exp ((shortAt P.H v o.history+riskAt v o.history)/(1-β)) := by
  let B (h : List Visit) := Real.exp ((shortAt P.H v h + riskAt v h)/(1-β))
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hboard : ∀ x ∈ order, x ∈ board n) (hi : Coherent P s) (h₀ : (ledger P v s.history).weight ≤ B s.history) :
      (ledger P v o.history).weight ≤ B o.history := by
    induction path with
    | nil => exact h₀
    | @cons x tail s s' o step rest ih =>
      have hx := hboard x (List.mem_cons_self ..)
      have cb (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : paperRule P m s x = some p) :
          (ledger P v (⟨x,p.val,d⟩::s.history)).weight ≤ B (⟨x,p.val,d⟩::s.history) := by
        have hh := (trial_chance_le P m hsmall.1 (hsmall.2 x hx).1 hp).trans (hm x hx)
        have hinc := update_upper P v x s hi hv p.val β ⟨p.property.1,hh⟩ hβ d
        apply (mul_le_mul_of_nonneg_left hinc (weight_nonneg P v _ hi.valid)).trans
        apply (mul_le_mul_of_nonneg_right h₀ (Real.exp_pos _).le).trans_eq
        rw [← Real.exp_add]
        congr 1
        simp only [shortAt,riskAt,Mixed.total,hd,ite_false]
        ring
      apply ih (fun y hy => hboard y (List.mem_cons_of_mem _ hy)) (coherent_step hsmall _ _ _ step hi)
      cases step with
      | skip => simpa [ledger,factor,B,shortAt,riskAt,Mixed.total] using h₀
      | failure p hp => exact cb p .failure (by decide) hp
      | success p hp _ => exact cb p .success (by decide) hp
  exact run order (initial n) o path hboard ⟨rfl,by simp [initial,valid],by simp [Traced,initial]⟩
    (by simp [initial,ledger,B,shortAt,riskAt,Mixed.total])

theorem retired_weight_ge (P : Policy) (v : Point) (past : List Visit)
    (h : (ledger P v past).phase = .retired) : P.limit ≤ (ledger P v past).weight := by
  induction past with
  | nil => contradiction
  | cons e past ih =>
    change nextPhase _ _ _ _ _ _ = _ at h
    unfold nextPhase at h
    split_ifs at h
    · simpa [ledger,coef,h,factor_zero] using ih h
    · assumption

theorem retired_risk_threshold {n : ℕ} (P : Policy) (m : Point → ℝ) (v : Point)
    (hv : v ∈ board n) (β : ℝ) (hβ : β < 1) (hsmall : Small P m n)
    (hm : ∀ x ∈ board n, m x*P.limit ≤ β) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (o : State n) (path : Path (paperRule P m) order (initial n) o)
    (hret : (ledger P v o.history).phase = .retired) :
    (1-β)*Real.log P.limit-shortAt P.H v o.history ≤ riskAt v o.history := by
  have h₀ := (retired_weight_ge P v _ hret).trans
    (weight_le_risk P m v hv β hβ hsmall hm order hboard o path)
  have h := (Real.log_le_iff_le_exp (by linarith [hsmall.1] : 0 < P.limit)).2 h₀
  have hh := (le_div_iff₀ (sub_pos.mpr hβ)).mp h
  linarith only [hh,show (1-β)*Real.log P.limit = Real.log P.limit*(1-β) from mul_comm ..]

end Wavefront.JointScan.Paper
