import Conjectures.NoThreeInLine.DensityGain.JointScanMixed

namespace Wavefront.JointScan.Mixed

open Finset

/-- Distinct-site mixed moments suffice for a power of a sum. When a new
index repeats a previous one, use the pathwise bound b. At most k old
indices can be chosen at each extension, regardless of earlier choices. -/
theorem sum_moment {A : Type} [DecidableEq A] (T : Tree A) (S : Finset Point)
    (Y : Point → A → ℝ) (mass : Point → ℝ) (k : ℕ) {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J)
    (hm : ∀ i ∈ S, 0 ≤ mass i)
    (hY : ∀ o ∈ T.support id, ∀ i ∈ S, 0 ≤ Y i o ∧ Y i o ≤ b)
    (mixed : ∀ U ⊆ S, U.card ≤ k →
      T.expect (fun o => ∏ i ∈ U, Y i o) ≤ J * ∏ i ∈ U, mass i) :
    T.expect (fun o => (∑ i ∈ S, Y i o)^k) ≤ J*((∑ i ∈ S, mass i) + k*b)^k := by
  classical
  let C := (∑ i ∈ S, mass i) + k*b
  have hC : 0 ≤ C := add_nonneg (sum_nonneg hm) (mul_nonneg (Nat.cast_nonneg _) hb)
  have extend (r : ℕ) (U : Finset Point) (hu : U ⊆ S) (hk : U.card + r ≤ k) :
      T.expect (fun o => (∏ i ∈ U, Y i o)*(∑ i ∈ S, Y i o)^r) ≤
        (J * ∏ i ∈ U, mass i) * C^r := by
    induction r generalizing U with
    | zero => simpa using mixed U hu (by omega)
    | succ r ih =>
      let y := fun o => ∑ i ∈ S, Y i o
      let g := fun o => ∏ i ∈ U, Y i o
      let D := (J * ∏ i ∈ U, mass i) * C^r
      have hD : 0 ≤ D := mul_nonneg (mul_nonneg hJ (prod_nonneg fun i hi => hm i (hu hi)))
        (pow_nonneg hC _)
      have hU := ih U hu (by omega)
      have term (i : Point) (hi : i ∈ S) :
          T.expect (fun o => (g o * Y i o) * (y o)^r) ≤
            D * (if i ∈ U then b else mass i) := by
        by_cases h : i ∈ U
        · rw [ite_eq_left h]
          calc
            _ ≤ T.expect (fun o => ((g o)*(y o)^r)*b) := by
              apply expect_mono_support
              intro o ho
              have hn : 0 ≤ g o * (y o)^r := mul_nonneg
                (prod_nonneg fun j hj => (hY o ho j (hu hj)).1)
                (pow_nonneg (sum_nonneg fun j hj => (hY o ho j hj).1) _)
              calc
                _ = (g o * (y o)^r) * Y i o := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (hY o ho i hi).2 hn
            _ = T.expect (fun o => g o * (y o)^r) * b := T.expect_scale _ _
            _ ≤ _ := mul_le_mul_of_nonneg_right hU hb
        · rw [ite_eq_right h]
          have ht := ih (insert i U) (insert_subset hi hu) (by simp [h]; omega)
          have he : (fun o => (g o * Y i o) * y o ^ r) =
              (fun o => (∏ j ∈ insert i U, Y j o) * (∑ j ∈ S, Y j o)^r) := by
            funext o
            simp only [prod_insert h,g,y]
            ring
          rw [he]
          refine ht.trans_eq ?_
          simp only [prod_insert h,D]
          ring
      have hsplit : (fun o => (∏ i ∈ U, Y i o)*(∑ i ∈ S, Y i o)^(r+1)) =
          (fun o => ∑ i ∈ S, ((g o * Y i o)*(y o)^r)) := by
        funext o
        simp only [← sum_mul,← mul_sum,g,y,pow_succ]
        ring
      rw [hsplit,Tree.expect_sum]
      apply (sum_le_sum term).trans
      rw [← mul_sum]
      have hfloor :
          (∑ i ∈ S, if i ∈ U then b else mass i) ≤ C := by
        calc
          _ ≤ ∑ i ∈ S, ((if i ∈ U then b else 0) + mass i) := by
            apply sum_le_sum
            intro i hi
            split_ifs <;> linarith [hm i hi]
          _ = (U.card : ℝ)*b + ∑ i ∈ S, mass i := by
            rw [sum_add_distrib,← sum_filter]
            have hf : S.filter (fun i => i ∈ U) = U := by
              ext i
              simp only [mem_filter]
              exact ⟨And.right,fun h => ⟨hu h,h⟩⟩
            rw [hf,sum_const,nsmul_eq_mul]
          _ ≤ C := by
            have hh : (U.card:ℝ) ≤ k := by exact_mod_cast (show U.card ≤ k by omega)
            dsimp [C]
            linarith [mul_le_mul_of_nonneg_right hh hb]
      exact (mul_le_mul_of_nonneg_left hfloor hD).trans_eq (by simp [D,pow_succ,mul_assoc])
  simpa [C] using extend k ∅ (empty_subset _) (by simp)
end Wavefront.JointScan.Mixed

