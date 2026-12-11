import Conjectures.NoThreeInLine.DensityGain.JointScanCorrelation
import Conjectures.NoThreeInLine.DensityGain.JointScanMomentSum

namespace Wavefront.JointScan.Mixed

open Finset

/-- Two distinct points on a carrier determine the same carrier. -/
theorem carrier_of_two {a b v w x : Point} (hv : Paper.col a b v) (hw : Paper.col a b w)
    (hne : v ≠ w) (hx : Paper.col v w x) : Paper.col a b x := by
  let A := (b.1:ℤ)-a.1
  let B := (b.2:ℤ)-a.2
  let u := (w.1:ℤ)-v.1
  let t := (w.2:ℤ)-v.2
  let p := (x.1:ℤ)-v.1
  let q := (x.2:ℤ)-v.2
  have h0 : A*t = B*u := by
    dsimp [A,B,t,u]
    unfold Paper.col at hv hw
    linear_combination hw-hv
  have h1 : u*q=t*p := hx
  have hh : A*q = B*p := by
    by_cases h : u = 0
    · have ht : t ≠ 0 := by
        intro ht
        apply hne
        apply Prod.ext <;> dsimp [u,t] at * <;> omega
      apply mul_left_cancel₀ ht
      linear_combination (q)*h0 + B*h1
    · apply mul_left_cancel₀ h
      linear_combination p*h0 + A*h1
  unfold Paper.col at hv ⊢
  dsimp [A,B,p,q] at hh
  linear_combination hv+hh

noncomputable def omitCarrier (a b : Point) : Mask := by
  classical exact fun _ x => decide (Paper.col a b x)

noncomputable def lineTerm (P : Paper.Policy) (m : Point → ℝ) (a b i : Point)
    (h : List Visit) : ℝ :=
  (if tried i h then stoppedWeight (untilTrial (masked P (omitCarrier a b)) i) h else 0)*m i

private theorem product_lineTerm (P : Paper.Policy) (m : Point → ℝ) (a b : Point)
    (U : Finset Point) (h : List Visit) :
    (∏ i ∈ U, lineTerm P m a b i h) =
      terminal U U ∅ m (masked P (omitCarrier a b)) h * ∏ i ∈ U, m i := by
  rw [terminal,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  cases ht : tried i h <;> simp [lineTerm,terminalObs,observable,hi,ht]

/-- Fixed-line high moment after deleting this line from every variable.
The sole pathwise input on the line terms is their pointwise bound b. -/
theorem line_sum_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (S : Finset Point) (hS : S ⊆ board n) (hcol : ∀ i ∈ S, Paper.col a b i)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β) (k : ℕ)
    (B : ℝ) (hB : 0 ≤ B)
    (ht : ∀ o ∈ (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).support id,
      ∀ i ∈ S, 0 ≤ lineTerm (Paper.criterion n ε m) m a b i o.history ∧
        lineTerm (Paper.criterion n ε m) m a b i o.history ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => (∑ i ∈ S, lineTerm (Paper.criterion n ε m) m a b i o.history)^k) ≤
      Real.exp (4*(k.choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*((∑ i ∈ S, m i) + k*B)^k := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let δ := (n:ℝ)^(-ε/2)+β
  have hδ : 0 ≤ δ := add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ
  apply sum_moment T S (fun i o => lineTerm P m a b i o.history) m k hB (Real.exp_pos _).le
    (fun i _ => hm i) ht
  intro U hu hk
  have allow : ∀ v ∈ U, ∀ w ∈ U, v ≠ w → ∀ x, Paper.col v w x →
      omitCarrier a b v x = false → omitCarrier a b w x = false → false = true := by
    intro v hv w hw hne x hx hm _
    have h := carrier_of_two (hcol v (hu hv)) (hcol w (hu hw)) hne hx
    simp [omitCarrier,h] at hm
  have hh := criterion_moment ε m small hm U U ∅ (hu.trans hS) (by simp) (omitCarrier a b)
    (by simp) order hboard β hβ hhalf hcap (fun _ => false) (fun _ => 0) allow (by simp)
  have he : T.expect (fun o => terminal U U ∅ m (masked P (omitCarrier a b)) o.history) ≤
      Real.exp (4 * (U.card.choose 2 : ℝ)*δ) := by
    simpa [T,P,δ,card_powersetCard,mul_assoc,mul_add] using hh
  have hrw : (fun o : State n => ∏ i ∈ U, lineTerm P m a b i o.history) =
      (fun o => terminal U U ∅ m (masked P (omitCarrier a b)) o.history * ∏ i ∈ U, m i) := by
    funext o
    exact product_lineTerm .. 
  rw [hrw,Tree.expect_scale]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hm i)
  apply he.trans (Real.exp_le_exp.mpr ?_)
  have hc : (U.card.choose 2 : ℝ) ≤ k.choose 2 := by exact_mod_cast Nat.choose_le_choose 2 hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) hδ

end Wavefront.JointScan.Mixed

