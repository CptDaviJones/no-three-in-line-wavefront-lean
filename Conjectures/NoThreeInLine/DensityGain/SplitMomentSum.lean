import Conjectures.NoThreeInLine.DensityGain.JointScanMixed

/-! Separate finitely many exceptional extensions when applying a
joint moment estimate to an ordered word of pairs. -/
namespace Wavefront.SplitMomentSum
open Finset JointScan
open scoped Classical

variable {ι Ω : Type}

def admissible (A : Finset ι) (l : List ι) := ∀ i ∈ l, i ∈ A

def dirty (bad : List ι → ι → Prop) : List ι → Prop
  | [] => False
  | i::l => dirty bad l ∨ bad l i

noncomputable def price (w : List ι → ι → ℝ) : List ι → ℝ
  | [] => 1
  | i::l => w l i * price w l

noncomputable def payoff (v : ι → Ω → ℝ) : List ι → Ω → ℝ
  | [],_ => 1
  | i::l,o => v i o * payoff v l o

private theorem adm_cons {A : Finset ι} {l : List ι} (h : admissible A l) {i : ι} (hi : i ∈ A) :
    admissible A (i::l) := by simpa [admissible] using And.intro hi h

private theorem price_nonneg (w : List ι → ι → ℝ) (hw : ∀ l i, 0 ≤ w l i) (l : List ι) :
    0 ≤ price w l := by
  induction l with
  | nil => exact zero_le_one
  | cons i l ih => exact mul_nonneg (hw l i) ih

noncomputable def allowance (J C R G : ℝ) (r : ℕ) (b : Prop) : ℝ :=
  if b then C*G^r else J*R^r+C*(G^r-R^r)

theorem moment (T : JointScan.Tree Ω) (A : Finset ι) (v : ι → Ω → ℝ) (Z : Ω → ℝ)
    (w : List ι → ι → ℝ) (bad : List ι → ι → Prop) (k : ℕ) (J C R B : ℝ)
    (hJ : 0 ≤ J) (hC : 0 ≤ C) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hw : ∀ l i, 0 ≤ w l i)
    (base : ∀ l : List ι, admissible A l → l.length = k →
      T.expect (fun o => Z o * payoff v l o) ≤ price w l * (if dirty bad l then C else J))
    (regular : ∀ l : List ι, admissible A l → l.length < k →
      (∑ i ∈ A.filter (fun i => ¬bad l i), w l i) ≤ R)
    (exceptional : ∀ l : List ι, admissible A l → l.length < k →
      (∑ i ∈ A.filter (bad l), w l i) ≤ B) :
    T.expect (fun o => Z o * (∑ i ∈ A, v i o)^k) ≤ J*R^k+C*((R+B)^k-R^k) := by
  classical
  let G := R+B
  have hg : 0 ≤ G := add_nonneg hR hB
  have hdom : R ≤ G := le_add_of_nonneg_right hB
  let y (o : Ω) := ∑ i ∈ A, v i o
  have bound (r : ℕ) (l : List ι) (hl : admissible A l) (hlen : l.length+r=k) :
      T.expect (fun o => Z o * payoff v l o * (y o)^r) ≤
        price w l * allowance J C R G r (dirty bad l) := by
    induction r generalizing l with
    | zero =>
      have h := base l hl (by omega)
      by_cases hbad : dirty bad l <;> simpa [allowance,hbad] using h
    | succ r ih =>
      have hg0 : 0 ≤ J*R^r+C*(G^r-R^r) := by
        exact add_nonneg (mul_nonneg hJ (pow_nonneg hR _))
          (mul_nonneg hC (sub_nonneg.mpr (pow_le_pow_left₀ hR hdom _)))
      have hb0 : 0 ≤ C*G^r := mul_nonneg hC (pow_nonneg hg _)
      have heq : (fun o => Z o * payoff v l o * (y o)^(r+1)) =
          fun o => ∑ i ∈ A, Z o * payoff v (i::l) o * (y o)^r := by
        funext o
        simp only [payoff,pow_succ,y]
        calc
          _ = (Z o * payoff v l o * (∑ i ∈ A, v i o)^r) * ∑ i ∈ A, v i o := by ring
          _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [heq,Tree.expect_sum]
      apply (sum_le_sum (fun i hi => ih (i::l) (adm_cons hl hi) (by simp; omega))).trans
      let a := fun i => price w (i::l) * allowance J C R G r (dirty bad (i::l))
      change (∑ i ∈ A, a i) ≤ _
      rw [← sum_filter_add_sum_filter_not A (bad l) a]
      have hx := exceptional l hl (by omega)
      have hgood := regular l hl (by omega)
      have hpre := price_nonneg w hw l
      have first : (∑ i ∈ A.filter (bad l), a i) ≤ B * (price w l * (C*G^r)) := by
        calc
          _ = ∑ i ∈ A.filter (bad l), w l i*(price w l*(C*G^r)) := by
            apply sum_congr rfl
            intro i hi
            dsimp only [a,price,dirty]
            simp [allowance,(mem_filter.mp hi).2,mul_assoc]
          _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hx (mul_nonneg hpre hb0)
      by_cases hbad : dirty bad l
      · have second : (∑ i ∈ A.filter (fun i => ¬bad l i), a i) ≤ R * (price w l * (C*G^r)) := by
          calc
            _ = ∑ i ∈ A.filter (fun i => ¬bad l i), w l i*(price w l*(C*G^r)) := by
              apply sum_congr rfl
              intro i _
              simp [a,dirty,price,allowance,hbad,mul_assoc]
            _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hgood (mul_nonneg hpre hb0)
        apply (add_le_add first second).trans_eq
        simp only [allowance,ite_eq_left hbad,pow_succ,G]
        ring
      · have second : (∑ i ∈ A.filter (fun i => ¬bad l i), a i) ≤
            R*(price w l*(J*R^r+C*(G^r-R^r))) := by
          calc
            _ = ∑ i ∈ A.filter (fun i => ¬bad l i), w l i*(price w l*(J*R^r+C*(G^r-R^r))) := by
              apply sum_congr rfl
              intro i hi
              simp [a,dirty,price,allowance,hbad,(mem_filter.mp hi).2,mul_assoc]
            _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right hgood (mul_nonneg hpre hg0)
        apply (add_le_add first second).trans_eq
        simp only [allowance,ite_eq_right hbad,pow_succ,G]
        ring
  simpa [price,payoff,allowance,dirty,y,G] using bound k [] (by simp [admissible]) (by simp)

end Wavefront.SplitMomentSum
