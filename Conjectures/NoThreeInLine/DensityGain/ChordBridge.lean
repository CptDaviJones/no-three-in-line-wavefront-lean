import Conjectures.NoThreeInLine.DensityGain.ProfileCap
import Conjectures.NoThreeInLine.DensityGain.RayStripGeometry
import Conjectures.NoThreeInLine.DensityGain.BoxCover

/-! The two reflected rays constitute the entire angular profile used
in the ordered sweep. The bridge keeps the four axis/sign choices and
the truncation of the chord numerator as in Prellberg, Appendix A. -/
namespace Wavefront.ChordBridge
open Slices RayGeometry ProfileCap Angular MeasureTheory Set

noncomputable def rayIntegralAt (r s : Bool) (x y m : ℝ) :=
  ∫ t in (0:ℝ)..1, rayValue r s (reflCoord r x) (reflCoord s y) m t

private theorem right_value (neg : Bool) (x y m t : ℝ) :
    rayValue false neg (reflCoord false x) (reflCoord neg y) m t =
      field (x+t) y t (radiusSq x y) (signedSlope neg m) := by
  cases neg <;> simp [rayValue,reflCoord,rootRadius,RayGeometry.slope,signedSlope,radiusSq]

private theorem left_value (neg : Bool) (x y m t : ℝ) :
    rayValue true (!neg) (reflCoord true x) (reflCoord (!neg) y) m t =
      field (x+(-t)) y (-t) (radiusSq x y) (signedSlope neg m) := by
  cases neg <;> simp [rayValue,reflCoord,rootRadius,RayGeometry.slope,signedSlope,radiusSq,
    field_eq_density] <;> ring_nf

theorem profile_eq_rays (x y m : ℝ) (neg : Bool) :
    profile x y (radiusSq x y) (signedSlope neg m) =
      rayIntegralAt false neg x y m + rayIntegralAt true (!neg) x y m := by
  let g (t : ℝ) := field (x+t) y t (radiusSq x y) (signedSlope neg m)
  have hg : IntervalIntegrable g volume (-1) 1 := field_interval_integrable ..
  have hl : IntervalIntegrable g volume (-1) 0 :=
    hg.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc le_rfl (by norm_num))
  have hr : IntervalIntegrable g volume 0 1 :=
    hg.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc (by norm_num) le_rfl)
  change (∫ t in (-1:ℝ)..1, g t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr, add_comm]
  unfold rayIntegralAt
  simp_rw [right_value, left_value]
  change _ = (∫ t in (0:ℝ)..1, g t) + ∫ t in (0:ℝ)..1, g (-t)
  rw [intervalIntegral.integral_comp_neg]
  simp

def chart (axis : Fin 2) (x y : ℝ) : ℝ × ℝ :=
  if axis = 0 then (x,y) else (y,x)

theorem axis_eq_chart (axis : Fin 2) (x y u : ℝ) :
    axisProfile x y axis u = profile (chart axis x y).1 (chart axis x y).2
      (radiusSq (chart axis x y).1 (chart axis x y).2) u := by
  unfold axisProfile chart
  split_ifs
  · rfl
  · simp [radiusSq, add_comm]

/-- Pointwise implication from the two individual ray majorants to the
nonnegative integer numerator, including the cap by the board width. -/
theorem profile_le_bin (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool)
    (x y m : ℝ)
    (hr : let p := chart axis x y
          10 * (IntegerRay.M : ℝ) * rayIntegralAt false neg p.1 p.2 m ≤
            (IntegerRay.ray (IntegerRay.transpose B axis) N a false neg : ℝ))
    (hl : let p := chart axis x y
          10 * (IntegerRay.M : ℝ) * rayIntegralAt true (!neg) p.1 p.2 m ≤
            (IntegerRay.ray (IntegerRay.transpose B axis) N a true (!neg) : ℝ)) :
    0 ≤ axisProfile x y axis (signedSlope neg m) ∧
      axisProfile x y axis (signedSlope neg m) ≤
        (IntegerRay.binBound B N axis neg a : ℝ)/(10*(IntegerRay.M:ℝ)) := by
  let p := chart axis x y
  rw [axis_eq_chart]
  change 0 ≤ profile p.1 p.2 _ _ ∧ profile p.1 p.2 _ _ ≤ _
  obtain ⟨h0,hcap⟩ := chord_cap p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
  refine ⟨h0,(le_div_iff₀ (by norm_num [IntegerRay.M,IntegerRay.Q])).2 ?_⟩
  let f := profile p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
  let M := (IntegerRay.M:ℝ)
  have hM : 0 ≤ M := by positivity
  have hcap' : f*(10*M) ≤ (31:ℝ)*M := by
    change f ≤ 31/10 at hcap
    nlinarith [mul_le_mul_of_nonneg_right hcap hM]
  have hsum : f*(10*M) ≤
      ((IntegerRay.ray (IntegerRay.transpose B axis) N a false neg +
        IntegerRay.ray (IntegerRay.transpose B axis) N a true (!neg):ℤ):ℝ) := by
    dsimp only [p] at *
    change profile _ _ _ _ * (10*M) ≤ _
    rw [profile_eq_rays,Int.cast_add,add_mul]
    change 10*M*_ ≤ _ at hr hl
    linarith
  have habs : (IntegerRay.chord B N a axis neg : ℝ) ≤
      (IntegerRay.binBound B N axis neg a : ℝ) := by
    unfold IntegerRay.binBound
    rw [← Int.cast_natCast (R := ℝ)]
    exact Int.cast_le.mpr (Int.le_natAbs (a := IntegerRay.chord B N a axis neg))
  apply le_trans _ habs
  unfold IntegerRay.chord
  rw [Int.cast_min,le_min_iff]
  exact ⟨by simpa [M] using hcap',hsum⟩

end Wavefront.ChordBridge
