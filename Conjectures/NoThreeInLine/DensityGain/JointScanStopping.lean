import Conjectures.NoThreeInLine.DensityGain.JointScan

/-! Stopped compensation on the actual finite Bernoulli histories. -/

namespace Wavefront.JointScan

open Finset

noncomputable def probabilityRule {n : ℕ} (active : State n → Point → Prop)
    (mass : Point → ℝ) (weight : State n → Point → ℝ) : Rule n := by
  classical
  exact fun s x => if h : active s x ∧ 0 ≤ mass x * weight s x ∧ mass x * weight s x ≤ 1 then
    some ⟨mass x * weight s x,h.2⟩ else none

theorem probabilityRule_active {n : ℕ} (active : State n → Point → Prop)
    (mass : Point → ℝ) (weight : State n → Point → ℝ) (s : State n) (x : Point)
    (ha : active s x) (h : 0 ≤ mass x * weight s x ∧ mass x * weight s x ≤ 1) :
    probabilityRule active mass weight s x = some ⟨mass x * weight s x,h⟩ := by
  simp [probabilityRule,ha,h]

theorem Tree.expect_sub {A : Type} (t : Tree A) (f g : A → ℝ) :
    t.expect (fun a => f a - g a) = t.expect f - t.expect g := by
  induction t with
  | leaf => rfl
  | trial p l r hl hr => simp only [Tree.expect,hl,hr]; ring

/-- Sum of conditional inclusion chances recorded at one site.
For a sweep without repetitions this consists of exactly one term. -/
noncomputable def chances (v : Point) (history : List Visit) : ℝ :=
  (history.map (fun h => if v = h.point then h.chance else 0)).sum

theorem site_balance {n : ℕ} (rule : Rule n) (v : Point) (order : List Point) (s : State n) :
    (scan rule order s).expect (fun o => (if v ∈ o.sites then (1:ℝ) else 0) -
        chances v o.history) =
      (if v ∈ s.sites then (1:ℝ) else 0) - chances v s.history := by
  classical
  induction order generalizing s with
  | nil => rfl
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : rule s x with
      | none => rw [ih]; simp [chances]
      | some p =>
        simp only [Tree.expect]
        rw [ih,ih]
        by_cases hv : v = x
        · subst v; simp [h.1,chances]; ring
        · simp [hv,chances]; ring
    · rw [dite_eq_right h,ih]; simp [chances]

theorem marginal_as_chances {n : ℕ} (rule : Rule n) (order : List Point) (v : Point) :
    marginal (boardLaw rule order) v =
      (scan rule order (initial n)).expect (fun o => chances v o.history) := by
  have h := site_balance rule v order (initial n)
  rw [Tree.expect_sub] at h
  simpa [marginal_as_expect, initial, chances, sub_eq_zero] using h

abbrev Coeff := List Visit → Point → ℝ

/-- Product of the paper's conditional-mean-one factors. The coefficient uses
only the history strictly before the current trial. Taking coefficient zero
after a stopping time freezes the weight exactly at the time of stopping. -/
noncomputable def stoppedWeight (a : Coeff) : List Visit → ℝ
  | [] => 1
  | v :: past => stoppedWeight a past * match v.result with
    | .skipped => 1
    | .failure => 1 / (1 - a past v.point * v.chance)
    | .success => (1 - a past v.point) / (1 - a past v.point * v.chance)

theorem stoppedWeight_freeze (a : Coeff) (v : Visit) (past : List Visit)
    (h : a past v.point = 0) : stoppedWeight a (v :: past) = stoppedWeight a past := by
  cases he : v.result <;> simp [stoppedWeight,he,h]

theorem denom_ne_zero {n : ℕ} (rule : Rule n) (a : Coeff)
    (ha : ∀ s x, a s x ≤ 1) (hp : ∀ s x p, rule s x = some p → p.val < 1)
    (s : State n) (x : Point) (p : Chance) (hg : rule s x = some p) :
    1 - a s.history x * p.val ≠ 0 := by
  have h := mul_le_mul_of_nonneg_right (ha s.history x) p.property.1
  have h' := hp s x p hg
  linarith

theorem stoppedWeight_mean {n : ℕ} (rule : Rule n) (a : Coeff)
    (hd : ∀ s x p, rule s x = some p → 1 - a s.history x * p.val ≠ 0)
    (order : List Point) (s : State n) :
    (scan rule order s).expect (fun o => stoppedWeight a o.history) = stoppedWeight a s.history := by
  classical
  induction order generalizing s with
  | nil => rfl
  | cons x tail ih =>
    rw [scan]
    by_cases h : x ∉ s.sites ∧ Legal n (insert x s.sites)
    · rw [dite_eq_left h]
      cases hr : rule s x with
      | none => rw [ih]; simp [stoppedWeight]
      | some p =>
        simp only [Tree.expect]
        rw [ih,ih]
        simp only [stoppedWeight]
        simp only [← mul_div_assoc, ← add_div]
        rw [div_eq_iff (hd s x p hr)]
        ring
    · rw [dite_eq_right h,ih]; simp [stoppedWeight]

/-- The loss at v is the mean of its saved mass minus its actual chance.
On a path where v is tried at chance mass[v] times its frozen weight, the
integrand vanishes. A skipped site has zero actual chance. -/
theorem site_loss {n : ℕ} (rule : Rule n) (a : Coeff)
    (hd : ∀ s x p, rule s x = some p → 1 - a s.history x * p.val ≠ 0)
    (mass : Point → ℝ) (order : List Point) (v : Point) :
    mass v - marginal (boardLaw rule order) v =
      (scan rule order (initial n)).expect
        (fun o => stoppedWeight a o.history * mass v - chances v o.history) := by
  rw [Tree.expect_sub,Tree.expect_scale,stoppedWeight_mean rule a hd,
    marginal_as_chances]
  simp [initial,stoppedWeight]

/-- Summing the stopped losses over the entire board gives exactly the
expected shortfall in cardinality. Each site's stopping rule may be different. -/
theorem board_loss {n : ℕ} (rule : Rule n) (a : Point → Coeff)
    (hd : ∀ v s x p, rule s x = some p → 1 - a v s.history x * p.val ≠ 0)
    (mass : Point → ℝ) (order : List Point) :
    (∑ v ∈ board n, mass v) - (boardLaw rule order).mean =
      (scan rule order (initial n)).expect (fun o =>
        ∑ v ∈ board n, (stoppedWeight (a v) o.history * mass v - chances v o.history)) := by
  rw [← sum_marginals, ← Finset.sum_sub_distrib, Tree.expect_sum]
  exact Finset.sum_congr rfl fun v _ => site_loss rule (a v) (hd v) mass order v

end Wavefront.JointScan
