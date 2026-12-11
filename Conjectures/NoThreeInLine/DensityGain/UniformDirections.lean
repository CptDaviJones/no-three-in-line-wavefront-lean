import Conjectures.NoThreeInLine.DensityGain.ProfileCap

/-! Uniformity of the primitive-direction approximation for the true
two-axis density field, including the reflected half of each axis. -/
namespace Wavefront.UniformDirections
open NoThreeInLineWavefront ProfileCap Slices Set MeasureTheory

noncomputable def K : ℝ := (31/10)^2
noncomputable def V : ℝ := 4*(541/5)^2
noncomputable def C : ℝ := (K+V)*(Real.pi^2/6)^2+K*|harmonicErrorConstant|

private theorem half_bound (g : ℝ → ℝ)
    (hv : eVariationOn g (Icc 0 1) ≤ ENNReal.ofReal V) (hk : ∀ u, 0 ≤ g u ∧ g u ≤ K) :
    halfError g ≤ C := by
  have hfin : BoundedVariationOn g (Icc 0 1) := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv
  have hvar : variationOnFromTo g (Icc 0 1) 0 1 ≤ V := by
    have h := (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hfin (a := 0) (b := 1))
    exact h.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hv).trans_eq
      (ENNReal.toReal_ofReal (by norm_num [V])))
  have hi : IntervalIntegrable g volume 0 1 :=
    hfin.intervalIntegrable (by rw [uIcc_of_le zero_le_one])
  have h0 := intervalIntegral.integral_nonneg (μ := volume) zero_le_one (fun u _ => (hk u).1)
  have hI : (∫ u in (0:ℝ)..1, g u) ≤ K := by
    have hc := intervalIntegral.integral_mono_on zero_le_one hi
      (intervalIntegrable_const (c := K)) (fun u _ => (hk u).2)
    simpa using hc
  unfold halfError C
  rw [abs_of_nonneg (hk 0).1,abs_of_nonneg h0]
  apply add_le_add (mul_le_mul_of_nonneg_right (add_le_add (hk 0).2 hvar) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) h0).trans
    (mul_le_mul_of_nonneg_right hI (abs_nonneg _))

noncomputable def g (x y : ℝ) (axis : Fin 2) (u : ℝ) : ℝ := (axisProfile x y axis u)^2

theorem axis_primitive_bound (x y : ℝ) (axis : Fin 2) (N : ℕ) (hn : 0 < N) :
    |signedDirectionSum (g x y axis) N -
      (∫ u in (-1:ℝ)..1, g x y axis u)*(6/Real.pi^2*Real.log N)| ≤ 2*C+K := by
  let f := g x y axis
  have hv (S : Set ℝ) : eVariationOn f S ≤ ENNReal.ofReal V := by
    change eVariationOn (fun u => (axisProfile x y axis u)^2) S ≤ _
    by_cases h : axis = 0 <;> simp only [axisProfile,h,ite_true,ite_false] <;> exact squared_profile_variation ..
  have hk (u : ℝ) : 0 ≤ f u ∧ f u ≤ K := by
    refine ⟨sq_nonneg _,?_⟩
    dsimp [f,g,axisProfile]
    split_ifs <;> exact pow_le_pow_left₀ (chord_cap ..).1 (chord_cap ..).2 2
  have hv' : eVariationOn (fun u : ℝ => f (-u)) (Icc 0 1) ≤ ENNReal.ofReal V := by
    apply (eVariationOn.comp_le_of_antitoneOn f (s := Set.univ) Neg.neg
      (fun x _ y _ hxy => neg_le_neg hxy) (fun _ _ => Set.mem_univ _)).trans (hv Set.univ)
  have h := signed_angular_bv f (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hv _)) N hn
  have ha := half_bound f (hv _) hk
  have hb := half_bound _ hv' (fun u => hk (-u))
  rw [abs_of_nonneg (hk 0).1] at h
  exact h.trans (by linarith [(hk 0).2])

theorem two_axes (x y : ℝ) (N : ℕ) (hn : 0 < N) :
    |(signedDirectionSum (g x y 0) N + signedDirectionSum (g x y 1) N) -
      energy x y*(6/Real.pi^2*Real.log N)| ≤ 2*(2*C+K) := by
  have h₀ := axis_primitive_bound x y 0 N hn
  have h₁ := axis_primitive_bound x y 1 N hn
  have he : energy x y = (∫ u in (-1:ℝ)..1, g x y 0 u)+(∫ u in (-1:ℝ)..1, g x y 1 u) :=
    intervalIntegral.integral_add (axis_integrable x y 0) (axis_integrable x y 1)
  rw [he,add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (by linarith)

end Wavefront.UniformDirections
