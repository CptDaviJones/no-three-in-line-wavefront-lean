import Conjectures.NoThreeInLine.DensityGain.CornerAllRoots
import Conjectures.NoThreeInLine.DensityGain.CornerCover

/-! Uniform angular bound on the closed unit square, including the
diagonal, shared bin boundaries and corners. -/
namespace Wavefront.CornerCover

private theorem checked_roots (leaf : BoxCover.Box → Bool) (depth : ℕ)
    (h : BoxCover.checkRoots leaf depth = true) :
    ∀ i j : Fin 6, BoxCover.check leaf depth (BoxCover.root i j) = true := by
  exact @of_decide_eq_true (∀ i j : Fin 6, BoxCover.check leaf depth (BoxCover.root i j) = true) _ h

theorem angular_bound {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    ProfileCap.energy x y ≤ 33/10 := by
  have hr : ∀ i j : Fin 6, BoxCover.check CornerRegions.leaf 5 (BoxCover.root i j) = true :=
    checked_roots CornerRegions.leaf 5 CornerRegions.all_roots
  exact whole_square (fun i j hij => @from_corner i j hij 5 (hr i j)) hx hy

end Wavefront.CornerCover

