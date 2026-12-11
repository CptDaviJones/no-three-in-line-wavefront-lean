import Conjectures.NoThreeInLine.DensityGain.CornerInterpolation
import Conjectures.NoThreeInLine.DensityGain.ChordBridge
import Conjectures.NoThreeInLine.DensityGain.BoardBoxes
import Conjectures.NoThreeInLine.DensityGain.CornerScore

/-! A single choice of barycentric weights represents the point in
every reflected and transposed coordinate system. -/
open Wavefront.Corners
namespace Wavefront.CornerCoordinates
open IntegerRay BoardBoxes CornerScore

noncomputable def fraction (k d : ℕ) (x : ℝ) : ℝ := ((M:ℝ)*x-k)/d

theorem fraction_mem {k d : ℕ} {x : ℝ} (hd : 0 < d)
    (hl : k ≤ (M:ℝ)*x) (hh : (M:ℝ)*x ≤ k+(d:ℝ)) :
    fraction k d x ∈ Set.Icc (0:ℝ) 1 := by
  have hr : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨div_nonneg (sub_nonneg.mpr hl) hr.le,(div_le_iff₀ hr).2 ?_⟩
  linarith

noncomputable def blend {b : IntegerRay.Box} {x y : ℝ} (hb : aligned b) (h : holds b x y) : Blend :=
  bilinear (fraction b.x b.width x) (fraction b.y b.width y)
    (fraction_mem hb.1 h.1 h.2.1) (fraction_mem hb.1 h.2.2.1 h.2.2.2)

private theorem original (b : IntegerRay.Box) (axis : Fin 2) (r s : Bool)
    (u v : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    let w := bilinear u v hu hv
    let xv := (b.x:ℝ)+u*b.width
    let yv := (b.y:ℝ)+v*b.width
    let p := ChordBridge.chart axis xv yv
    let vs := coordinates b axis r s
    w.avg (fun z => (vs.1.get z:ℝ)) = (if r then M-p.1 else p.1) ∧
      w.avg (fun z => (vs.2.get z:ℝ)) = (if s then M-p.2 else p.2) := by
  fin_cases axis <;> cases r <;> cases s <;>
    simp [Blend.avg,bilinear,coordinates,transpose,vertexOffset,Four.map,Four.get,
      ChordBridge.chart,Fin.sum_univ_succ] <;> constructor <;> ring

theorem mean_coordinates {b : IntegerRay.Box} {x y : ℝ} (hb : aligned b) (h : holds b x y)
    (axis : Fin 2) (r s : Bool) :
    let vs := coordinates b axis r s
    let p := ChordBridge.chart axis x y
    (blend hb h).avg (fun z => (vs.1.get z:ℝ)) = M*RayGeometry.reflCoord r p.1 ∧
      (blend hb h).avg (fun z => (vs.2.get z:ℝ)) = M*RayGeometry.reflCoord s p.2 := by
  have hbase (k : ℕ) (u : ℝ) :
      (k:ℝ)+fraction k b.width u*b.width = (M:ℝ)*u := by
    have hd : (b.width:ℝ) ≠ 0 := by exact_mod_cast hb.1.ne'
    simp [fraction,div_mul_cancel₀ _ hd]
  have hh := original b axis r s _ _ (fraction_mem hb.1 h.1 h.2.1) (fraction_mem hb.1 h.2.2.1 h.2.2.2)
  dsimp only at hh ⊢
  rw [hbase,hbase] at hh
  change _ ∧ _ at hh
  dsimp only [blend]
  rw [hh.1,hh.2]
  fin_cases axis <;> cases r <;> cases s <;>
    simp [RayGeometry.reflCoord, ChordBridge.chart,mul_sub] 

end Wavefront.CornerCoordinates
