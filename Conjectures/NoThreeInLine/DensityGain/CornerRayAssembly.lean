import Conjectures.NoThreeInLine.DensityGain.CornerEnergy
import Conjectures.NoThreeInLine.DensityGain.CornerGeometry
import Conjectures.NoThreeInLine.DensityGain.CornerCoordinates

/-! Sum the local signed-jump bounds with one blend for the original
spatial box. Transposition and reflections preserve the four vertex labels. -/

open Finset MeasureTheory Set
namespace Wavefront.Corners

open IntegerRay CornerScore CornerGeometry RayGeometry JumpScale BoardBoxes
open ChordBridge ProfileCap

private theorem sum_from (J n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ range n, if J ≤ j then f j else 0) = ∑ u ∈ range (n-J), f (J+u) := by
  have h : (range n).filter (fun j => J ≤ j) = Finset.Ico J n := by
    ext j; simp only [mem_filter, Finset.mem_range, Finset.mem_Ico]; tauto
  rw [← sum_filter, h, sum_Ico_eq_sum_range]

private theorem rayVec_get_full (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2)
    (r s : Bool) (v : Fin 4) :
    let p := setup B N a axis r s
    ((rayVec B N a axis r s).get v : ℝ) =
      ∑ i : Fin 6, ∑ j ∈ range 7, if p.firstRow ≤ j then
        ((jumpVec p N a i j r s).get v : ℝ) else 0 := by
  intro p
  simp_rw [sum_from]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range (7-p.firstRow),
    ((jumpVec p N a i (p.firstRow+j) r s).get v : ℝ)) 6]
  simp only [rayVec, fourSum_get, zero_add, Int.cast_sum, p]

/-- It suffices to prove the signed jump on the actual ray for the indices
visited by the integer score. The bound is independent of the slope inside
its bin, and the same blend is used for all four charts. -/
def LocalJumpBounds (w : Blend) (B : IntegerRay.Box) (N : ℕ) (x y : ℝ) : Prop :=
  ∀ (axis : Fin 2) (r s : Bool) (a : ℕ), a < N →
    let p := setup B N a axis r s
    let q := chart axis x y
    ∀ (i : Fin 6) (j : ℕ), p.firstRow ≤ j → j < 7 →
    let c := jump r s i.val p.firstRow j
    (c:ℝ) * widthAt r s N a i.val p.firstRow j (decide (0<c))
      (M*reflCoord r q.1) (M*reflCoord s q.2) ≤
      w.avg (fun v => ((jumpVec p N a i.val j r s).get v : ℝ))

private theorem holds_chart {B : IntegerRay.Box} {x y : ℝ} (h : holds B x y) (axis : Fin 2) :
    holds (transpose B axis) (chart axis x y).1 (chart axis x y).2 := by
  fin_cases axis
  · exact h
  · exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

theorem ray_bound_of_jumps {B : IntegerRay.Box} {x y : ℝ} (hb : aligned B) (hxy : holds B x y)
    (w : Blend) {N : ℕ} (hN : 0 < N) (hj : LocalJumpBounds w B N x y)
    (axis : Fin 2) (r s : Bool) (a : ℕ) (ha : a < N) (m : ℝ)
    (hm : m ∈ Ioo ((a : ℝ)/N) (((a:ℝ)+1)/N)) :
    let q := chart axis x y
    10*(M:ℝ)*rayIntegralAt r s q.1 q.2 m ≤
      w.avg (fun v => ((rayVec B N a axis r s).get v : ℝ)) := by
  intro q
  let T := transpose B axis
  let p := setup B N a axis r s
  let Y := reflect s T.y T.width
  let J := Y/Q
  let xp := reflCoord r q.1
  let yp := reflCoord s q.2
  have hd : T.width = B.width := by fin_cases axis <;> rfl
  have hJ : p.firstRow = J := by change _ = reflect s _ T.width / Q; rw [hd]; rfl
  have hab := aligned_transpose hb axis
  have hqp := holds_chart hxy axis
  have hrow := reflected_holds hab.2.2.1 hqp.2.2.1 hqp.2.2.2 s
  change (Y:ℝ) ≤ M*yp ∧ (M:ℝ)*yp ≤ (Y:ℝ)+T.width at hrow
  obtain ⟨hboard,halign⟩ := hab.2.2.2 s
  have hY₀ : 0 ≤ (M:ℝ)*yp := (Nat.cast_nonneg _).trans hrow.1
  have hY₁ : (M:ℝ)*yp ≤ M := hrow.2.trans (by exact_mod_cast hboard)
  have hedges (j : ℕ) (h : J < j) : (M:ℝ)*yp ≤ ((j*Q:ℕ):ℝ) := by
    exact hrow.2.trans (by exact_mod_cast halign.trans (Nat.mul_le_mul_right Q h))
  have hmpos : 0 < m := (by positivity : 0 ≤ (a:ℝ)/N).trans_lt hm.1
  have hgeom := ray_width_bound r s xp yp m N a J hN hmpos hm.1.le hm.2.le hY₀ hY₁
    (first_row_le hrow.1) hedges
  apply hgeom.trans
  rw [← hJ]
  have hfull : (fun v => ((rayVec B N a axis r s).get v : ℝ)) =
      fun v => ∑ i : Fin 6, ∑ j ∈ range 7, if p.firstRow ≤ j then
        ((jumpVec p N a i.val j r s).get v : ℝ) else 0 :=
    funext (rayVec_get_full B N a axis r s)
  rw [hfull, w.sum]
  apply sum_le_sum
  intro i _
  rw [w.sum]
  apply sum_le_sum
  intro j hj7
  by_cases h : p.firstRow ≤ j
  · simp only [ite_eq_left h]
    exact hj axis r s a ha i j h (Finset.mem_range.mp hj7)
  · simp only [ite_eq_right h, w.const, le_refl]

theorem energy_of_local_jumps {B : IntegerRay.Box} {x y : ℝ}
    (hb : aligned B) (hxy : holds B x y) (N peak : ℕ) (hN : 0 < N)
    (hs : CornerScore.score B N ≤ N * peak)
    (hj : LocalJumpBounds (CornerCoordinates.blend hb hxy) B N x y) :
    energy x y ≤ (peak:ℝ)/(100*M^2) := by
  apply energy_of_ray_bounds (CornerCoordinates.blend hb hxy) B N peak x y hN hs
  intro axis r s a ha m hm
  exact ray_bound_of_jumps hb hxy _ hN hj axis r s a ha m hm

end Wavefront.Corners
