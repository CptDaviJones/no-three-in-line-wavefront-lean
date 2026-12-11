import Conjectures.NoThreeInLine.DensityGain.BoxCover
import Conjectures.NoThreeInLine.DensityGain.RayStripGeometry

/-! Dyadic boxes remain inside a single matrix cell along each coordinate,
including after reflection and transposition. -/
namespace Wavefront.BoardBoxes
open IntegerRay

def alignedCoord (D k : ℕ) : Prop :=
  k+D ≤ M ∧ ∀ flip : Bool,
    let c := reflect flip k D
    c+D ≤ M ∧ c+D ≤ (c/Q+1)*Q

def aligned (B : IntegerRay.Box) : Prop :=
  0 < B.width ∧ alignedCoord B.width B.x ∧ alignedCoord B.width B.y

def holds (B : IntegerRay.Box) (x y : ℝ) : Prop :=
  (B.x : ℝ) ≤ (M:ℝ)*x ∧ (M:ℝ)*x ≤ B.x+(B.width:ℝ) ∧
  (B.y : ℝ) ≤ (M:ℝ)*y ∧ (M:ℝ)*y ≤ B.y+(B.width:ℝ)

private theorem aligned_dyadic (l i : ℕ) (hl : l ≤ 11)
    (hi : i < 6*2^l) :
    alignedCoord (2^(15-l)) (i*(2^(15-l))) := by
  unfold alignedCoord
  constructor
  · interval_cases l <;> norm_num [M,Q] at * <;> omega
  · intro flip
    cases flip <;> interval_cases l <;> norm_num [reflect,M,Q] at * <;> omega

theorem aligned_integerBox (b : BoxCover.Box) (hb : BoxCover.onBoard b) (hl : b.level ≤ 11) :
    aligned (BoxCover.integerBox b) := by
  exact ⟨by dsimp [BoxCover.integerBox, BoxCover.integerWidth]; positivity,
    aligned_dyadic _ _ hl hb.1, aligned_dyadic _ _ hl hb.2⟩

theorem aligned_transpose {B : IntegerRay.Box} (hb : aligned B) (axis : Fin 2) :
    aligned (transpose B axis) := by
  unfold transpose
  split_ifs
  · exact hb
  · exact ⟨hb.1,hb.2.2,hb.2.1⟩

theorem reflected_holds {k d : ℕ} (h : k+d ≤ M) {x : ℝ}
    (hx : k ≤ (M:ℝ)*x) (hx' : (M:ℝ)*x ≤ k+(d:ℝ)) (r : Bool) :
    (reflect r k d:ℝ) ≤ M*RayGeometry.reflCoord r x ∧
    (M:ℝ)*RayGeometry.reflCoord r x ≤ reflect r k d+(d:ℝ) := by
  cases r
  · exact ⟨hx,hx'⟩
  · simp only [reflect,RayGeometry.reflCoord,ite_true,Nat.cast_sub h,Nat.cast_add]
    constructor <;> linarith

end Wavefront.BoardBoxes
