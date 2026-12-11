import Conjectures.NoThreeInLine.DensityGain.CornerAffine
import Conjectures.NoThreeInLine.DensityGain.CornerChoices
import Conjectures.NoThreeInLine.DensityGain.CornerRounding
import Conjectures.NoThreeInLine.DensityGain.CornerRayAssembly

/-! Soundness of the four-corner integer score for the density field. -/
open Wavefront.Corners
namespace Wavefront.CornerProof
open IntegerRay CornerGeometry CornerScore CornerCoordinates ChordBridge RayGeometry

private theorem bounds_at (p : Setup) (N a i j : ℕ) (upper : Bool) (k v : Fin 4) :
    let R : ℝ := ((i+1)*Q:ℕ)
    bounds p N a i j upper k v =
      ![(Q:ℝ),R-(p.xs.get v:ℝ),
        R-(if upper then (p.down.get v:ℝ) else (p.up.get v:ℝ)),
        if j=p.firstRow then (Q:ℝ) else R-((crossingVec p N a j upper).get v:ℝ)] k := by
  fin_cases k <;> cases upper <;> by_cases h : j=p.firstRow <;>
    simp [bounds,branchVectors,remaining,Four.get_fill,Four.get_map,h]

private theorem vertex_bounds (B : IntegerRay.Box) (N a i j : ℕ) (axis : Fin 2) (r s : Bool)
    (hn : 0 < N) (k v : Fin 4) (hj : (setup B N a axis r s).firstRow ≤ j) :
    let p := setup B N a axis r s
    let X : ℝ := p.xs.get v
    let Y : ℝ := p.ys.get v
    branches r s N a i p.firstRow j true X Y k ≤ bounds p N a i j true k v ∧
      bounds p N a i j false k v ≤ branches r s N a i p.firstRow j false X Y k := by
  intro p X Y
  have hr := start_rounding B N a axis r s v hn
  change ((p.down.get v:ℝ) ≤ startAt r s N a X Y ∧ startAt r s N a X Y ≤ (p.up.get v:ℝ)) at hr
  have hc := crossing_rounding p N a j v
  rw [bounds_at,bounds_at]
  let R : ℝ := ((i+1)*Q:ℕ)
  fin_cases k
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨le_rfl,le_rfl⟩
  · exact ⟨sub_le_sub_left hr.1 R,sub_le_sub_left hr.2 R⟩
  · change R-proxyCut N a i p.firstRow j true X Y ≤
        (if j=p.firstRow then (Q:ℝ) else R-((crossingVec p N a j true).get v:ℝ)) ∧
       (if j=p.firstRow then (Q:ℝ) else R-((crossingVec p N a j false).get v:ℝ)) ≤
        R-proxyCut N a i p.firstRow j false X Y
    by_cases h : j=p.firstRow
    · simp [proxyCut,h,R,Nat.cast_mul,Nat.cast_add,add_mul]
    · change p.firstRow ≤ j at hj
      have hlt : ¬ j ≤ p.firstRow := by omega
      simp only [proxyCut,ite_eq_right hlt,ite_eq_right h]
      exact ⟨sub_le_sub_left hc.1 R,sub_le_sub_left hc.2 R⟩

set_option maxHeartbeats 1500000 in
theorem all_jumps {B : IntegerRay.Box} {x y : ℝ} (hb : BoardBoxes.aligned B)
    (hxy : BoardBoxes.holds B x y) (N : ℕ) (hn : 0 < N) :
    LocalJumpBounds (blend hb hxy) B N x y := by
  let w := blend hb hxy
  intro axis r s a _ p q i j hj _
  let c := JumpScale.jump r s i.val p.firstRow j
  let X (z : Fin 4) : ℝ := p.xs.get z
  let Y (z : Fin 4) : ℝ := p.ys.get z
  let pos := decide (0 < c)
  let A (k : Fin 4) := branches r s N a i.val p.firstRow j pos (w.avg X) (w.avg Y) k
  let av (k z : Fin 4) := branches r s N a i.val p.firstRow j pos (X z) (Y z) k
  let hi := bounds p N a i.val j true
  let lo := bounds p N a i.val j false
  have ha (k : Fin 4) : A k = w.avg (av k) := branch_mean .. 
  obtain ⟨pick,useLower,hchoice⟩ := jumpVec_eq_vertexJump p N a i.val j r s
  have hpx := mean_coordinates hb hxy axis r s
  change w.avg X = M*reflCoord r q.1 ∧ w.avg Y = M*reflCoord s q.2 at hpx
  change (c:ℝ)*widthAt r s N a i.val p.firstRow j pos (M*reflCoord r q.1) (M*reflCoord s q.2) ≤ _
  rw [← hpx.1, ← hpx.2,width_branches]
  simp_rw [hchoice]
  change (c:ℝ)*max 0 (min4 A) ≤ w.avg (vertexJump (c:ℝ) pick useLower hi lo)
  by_cases hp : 0 < c
  · have hh (k v : Fin 4) : av k v ≤ hi k v := by
      dsimp only [av]
      rw [show pos = true from decide_eq_true hp]
      exact (vertex_bounds B N a i.val j axis r s hn k v hj).1
    have h := signed_jump_major w (c:ℝ) pick useLower A av hi av ha hh (fun _ _ => le_rfl)
    have hc : (0:ℝ)<c := by exact_mod_cast hp
    have he : vertexJump (c:ℝ) pick useLower hi av = vertexJump (c:ℝ) pick useLower hi lo := by
      funext v
      simp only [vertexJump,ite_eq_left hc]
    rwa [he] at h
  · have hh (k v : Fin 4) : lo k v ≤ av k v := by
      dsimp only [av]
      rw [show pos = false from decide_eq_false hp]
      exact (vertex_bounds B N a i.val j axis r s hn k v hj).2
    have h := signed_jump_major w (c:ℝ) pick useLower A av av lo ha (fun _ _ => le_rfl) hh
    have hc : ¬(0:ℝ)<c := by exact_mod_cast hp
    have he : vertexJump (c:ℝ) pick useLower av lo = vertexJump (c:ℝ) pick useLower hi lo := by
      funext v
      simp only [vertexJump,ite_eq_right hc]
    rwa [he] at h

theorem energy_of_corner_score {B : IntegerRay.Box} {x y : ℝ} (hb : BoardBoxes.aligned B)
    (hxy : BoardBoxes.holds B x y) {N peak : ℕ} (hn : 0 < N)
    (hs : CornerScore.score B N ≤ N*peak) :
    ProfileCap.energy x y ≤ (peak:ℝ)/(100*(M:ℝ)^2) :=
  energy_of_local_jumps hb hxy N peak hn hs (all_jumps hb hxy N hn)

end Wavefront.CornerProof
