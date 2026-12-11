import Conjectures.NoThreeInLine.DensityGain.CornerGeometry
import Conjectures.NoThreeInLine.DensityGain.CornerCoordinates

/-! Affine tails commute with a common spatial blend. -/
open Wavefront.Corners
namespace Wavefront.CornerGeometry
open IntegerRay

theorem avg_sub (w : Blend) (f g : Fin 4 → ℝ) :
    w.avg (fun z => f z-g z) = w.avg f-w.avg g := by
  simp [Blend.avg,mul_sub,Finset.sum_sub_distrib]

theorem avg_div (w : Blend) (f : Fin 4 → ℝ) (c : ℝ) :
    w.avg (fun z => f z/c) = w.avg f/c := by
  simp [Blend.avg,← mul_div_assoc,Finset.sum_div]

noncomputable def branches (r s : Bool) (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) : Fin 4 → ℝ :=
  let R : ℝ := ((i+1)*Q:ℕ)
  ![Q,R-X,R-startAt r s N a X Y,R-proxyCut N a i J j pos X Y]

theorem width_branches (r s : Bool) (N a i J j : ℕ) (pos : Bool) (X Y : ℝ) :
    widthAt r s N a i J j pos X Y = max 0 (min4 (branches r s N a i J j pos X Y)) := by
  let R : ℝ := ((i+1)*Q:ℕ)
  let b := R-X
  let c := R-startAt r s N a X Y
  let d := R-proxyCut N a i J j pos X Y
  change max (0:ℝ) (min (Q:ℝ) (min b (min c d))) = max 0 (min (min (Q:ℝ) b) (min c d))
  ac_rfl

theorem branch_mean (r s : Bool) (N a i J j : ℕ) (pos : Bool) (w : Blend) (X Y : Fin 4 → ℝ)
    (k : Fin 4) :
    branches r s N a i J j pos (w.avg X) (w.avg Y) k =
      w.avg (fun z => branches r s N a i J j pos (X z) (Y z) k) := by
  let R : ℝ := ((i+1)*Q:ℕ)
  fin_cases k
  · exact (w.const _).symm
  · change R-w.avg X = w.avg (fun z => R-X z)
    rw [avg_sub,w.const]
  · change R-startAt r s N a (w.avg X) (w.avg Y) = w.avg (fun z => R-startAt r s N a (X z) (Y z))
    simp only [startAt,avg_sub,avg_div,w.const,w.add,w.smul]
  · change R-proxyCut N a i J j pos (w.avg X) (w.avg Y) = w.avg (fun z => R-proxyCut N a i J j pos (X z) (Y z))
    by_cases h : j ≤ J
    · simp [proxyCut,h,w.const]
    · cases pos <;> by_cases ha : a=0 <;>
        simp [proxyCut,h,crossAt,ha,avg_sub,avg_div,w.const,w.add,w.smul]

end Wavefront.CornerGeometry
