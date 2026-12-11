import Conjectures.NoThreeInLine.DensityGain.CornerScore
import Conjectures.NoThreeInLine.DensityGain.RegionalWideScores

namespace Wavefront.CornerRegions

open BoxCover

def leaf (b : Box) : Bool :=
  decide (b.level ≤ 11 ∧ ∃ n : Fin 32769, 0 < n.val ∧
    CornerScore.score (integerBox b) n.val ≤ RegionalWideScores.peak * n.val)

theorem from_score (b : Box) (n depth : ℕ) (hl : b.level ≤ 11)
    (hn : 0 < n) (hmax : n < 32769)
    (hs : CornerScore.score (integerBox b) n ≤ RegionalWideScores.peak * n) :
    check leaf depth b = true :=
  check_of_leaf (decide_eq_true ⟨hl, ⟨n, hmax⟩, hn, hs⟩) depth

theorem combine (b : Box) (d : ℕ)
    (h00 : check leaf d (child b 0 0) = true) (h01 : check leaf d (child b 0 1) = true)
    (h10 : check leaf d (child b 1 0) = true) (h11 : check leaf d (child b 1 1) = true) :
    check leaf (d+1) b = true := by
  apply check_of_children
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end Wavefront.CornerRegions
