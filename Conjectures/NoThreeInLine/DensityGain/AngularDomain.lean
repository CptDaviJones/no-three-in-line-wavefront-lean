import Conjectures.NoThreeInLine.DensityGain.BoardBoxes
import Conjectures.NoThreeInLine.DensityGain.ChordBridge
import Conjectures.NoThreeInLine.DensityGain.SingleRayBound
import Conjectures.NoThreeInLine.DensityGain.RegionalScores

/-! Soundness of the angular certificate for the actual wavefront profile
at every point of the closed square. -/

namespace Wavefront.AngularDomain
open IntegerRay BoardBoxes ChordBridge RayGeometry ProfileCap Angular

private theorem single_point_ray {B : IntegerRay.Box} {N a : ℕ} {x y m : ℝ}
    (hB : aligned B) (h : holds B x y) (r s : Bool)
    (hn : 0 < N) (hm : 0 < m) (hl : (a:ℝ)/N ≤ m) (hu : m ≤ ((a:ℝ)+1)/N) :
    10*(M:ℝ)*rayIntegralAt r s x y m ≤ (ray B N a r s : ℝ) := by
  obtain ⟨hx,hx'⟩ := reflected_holds hB.2.1.1 h.1 h.2.1 r
  obtain ⟨hy,hy'⟩ := reflected_holds hB.2.2.1 h.2.2.1 h.2.2.2 s
  obtain ⟨hb,ha⟩ := hB.2.2.2 s
  have hr := single_ray_bound B N a r s _ _ m hn hm hl hu hb ha hx hx' hy hy'
  change rayIntegralAt r s x y m ≤ _ at hr
  rw [mul_comm (10*(M:ℝ))]
  exact (le_div_iff₀ (by norm_num [M,Q])).1 hr

private theorem chart_holds {B : IntegerRay.Box} {x y : ℝ} (h : holds B x y) (axis : Fin 2) :
    holds (transpose B axis) (chart axis x y).1 (chart axis x y).2 := by
  fin_cases axis
  · exact h
  · exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1⟩

/-- Every closed spatial box with a certified integer score bounds the
two-axis integral at each of its points, including edges and corners. -/
theorem energy_of_score {B : IntegerRay.Box} {N peak : ℕ} {x y : ℝ}
    (hB : aligned B) (h : holds B x y) (hn : 0 < N)
    (hs : score B N ≤ peak*N) :
    energy x y ≤ (peak:ℝ)/(100*(M:ℝ)^2) := by
  apply energy_le_integer_certificate hn (show 0 < M by decide) (axisProfile x y)
    (binBound B N) peak (axis_integrable x y)
  · intro axis neg a _ m hm
    have hp : 0 < m := lt_of_le_of_lt (by positivity : 0 ≤ (a:ℝ)/N) hm.1
    apply profile_le_bin
    · exact single_point_ray (aligned_transpose hB axis) (chart_holds h axis)
        false neg hn hp hm.1.le hm.2.le
    · exact single_point_ray (aligned_transpose hB axis) (chart_holds h axis)
        true (!neg) hn hp hm.1.le hm.2.le
  · rwa [← score_eq, Nat.mul_comm N]

theorem energy_of_leaf {b : BoxCover.Box} {x y : ℝ} {n peak : ℕ}
    (hb : BoxCover.onBoard b) (hl : b.level ≤ 11) (h : BoxCover.contains b x y)
    (hn : 0 < n) (hs : score (BoxCover.integerBox b) n ≤ peak*n) :
    energy x y ≤ (peak:ℝ)/(100*(M:ℝ)^2) :=
  energy_of_score (aligned_integerBox b hb hl)
    (BoxCover.integer_box_contains (le_trans hl (by decide)) h) hn hs

theorem actual_leaf_sound (b : BoxCover.Box) (hb : BoxCover.onBoard b) (_ : b.ix ≤ b.iy)
    (hc : RegionalScores.leaf b = true) (x y : ℝ) (_ : x ≤ y) (h : BoxCover.contains b x y) :
    energy x y ≤ (RegionalScores.peak:ℝ)/(100*(M:ℝ)^2) := by
  obtain ⟨hl,n,hn,hs⟩ := of_decide_eq_true hc
  exact energy_of_leaf hb hl h hn hs

theorem entire_square {fuel : ℕ} (hc : BoxCover.checkRoots RegionalScores.leaf fuel = true)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    energy x y ≤ (RegionalScores.peak:ℝ)/(100*(M:ℝ)^2) :=
  BoxCover.full_square_sound actual_leaf_sound (fun a b h => (energy_swap a b) ▸ h) hc hx hy

end Wavefront.AngularDomain
