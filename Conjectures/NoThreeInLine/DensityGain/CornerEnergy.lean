import Conjectures.NoThreeInLine.DensityGain.CornerInterpolation
import Conjectures.NoThreeInLine.DensityGain.CornerScore
import Conjectures.NoThreeInLine.DensityGain.ChordBridge

/-! Connect the four natural integer endpoint scores to the actual angular
energy. The geometric inputs are bounds on the two individual ray integrals. -/

open Finset Set MeasureTheory
namespace Wavefront.Corners

open CornerScore ChordBridge Angular ProfileCap Slices

private theorem squareVec_major (w : Blend) (B : IntegerRay.Box) (N a : ℕ)
    (axis : Fin 2) (neg : Bool) {F : ℝ} (hf : 0 ≤ F) (hc : F ≤ 31*IntegerRay.M)
    (hs : F ≤ w.avg (fun v =>
      ((rayVec B N a axis false neg).get v : ℝ) + ((rayVec B N a axis true (!neg)).get v : ℝ))) :
    F^2 ≤ w.avg (fun v => ((squareVec B N a axis neg).get v : ℝ)) := by
  let z := (rayVec B N a axis false neg).add (rayVec B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs^2)
  let cap := (31*IntegerRay.M)^2
  have hz : F ≤ w.avg (fun v => (z.get v : ℝ)) := by
    simpa only [z, Four.add, Four.get_zip, Int.cast_add] using hs
  change F^2 ≤ w.avg (fun v => ((if 4*cap < sq.sum then Four.fill cap else sq).get v : ℝ))
  by_cases h : 4*cap < sq.sum
  · simp only [ite_eq_left h, Four.get_fill, w.const]
    exact_mod_cast pow_le_pow_left₀ hf hc 2
  · simp only [ite_eq_right h, sq, Four.get_map, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    exact (pow_le_pow_left₀ hf hz 2).trans (w.jensen_square (fun v => (z.get v : ℝ)))

/-- Once each positive ray is bounded by the common spatial blend of the
corresponding four integers, the computed pointwise score bounds J. -/
theorem energy_of_ray_bounds (w : Blend) (B : IntegerRay.Box) (N peak : ℕ)
    (x y : ℝ) (hN : 0 < N) (hscore : score B N ≤ N * peak)
    (hray : ∀ (axis : Fin 2) (r s : Bool) (a : ℕ), a < N →
      ∀ m ∈ Ioo ((a : ℝ)/N) (((a:ℝ)+1)/N),
      let p := chart axis x y
      10*(IntegerRay.M:ℝ)* rayIntegralAt r s p.1 p.2 m ≤
        w.avg (fun v => ((rayVec B N a axis r s).get v : ℝ))) :
    energy x y ≤ (peak:ℝ)/(100*IntegerRay.M^2) := by
  have hM : 0 < IntegerRay.M := by decide
  apply energy_of_corner_scores w hN hM (axisProfile x y)
    (fun axis neg i v => (squareVec B N i axis neg).get v) peak (axis_integrable x y)
  · intro axis neg a ha m hbin
    let p := chart axis x y
    let f := profile p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
    rw [axis_eq_chart]
    obtain ⟨hf, hc⟩ := chord_cap p.1 p.2 (radiusSq p.1 p.2) (signedSlope neg m)
    refine ⟨hf, squareVec_major w B N a axis neg ?_ ?_ ?_⟩
    · exact mul_nonneg (by positivity) hf
    · change 10*(IntegerRay.M:ℝ)*f ≤ 31*(IntegerRay.M:ℝ)
      change f ≤ 31/10 at hc
      have h := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 10*(IntegerRay.M:ℝ))
      linarith
    · have h₀ := hray axis false neg a ha m hbin
      have h₁ := hray axis true (!neg) a ha m hbin
      rw [w.add, profile_eq_rays, mul_add]
      exact add_le_add h₀ h₁
  · intro v
    exact (vertex_total_le_score B N v).trans hscore

end Wavefront.Corners
