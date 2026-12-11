import Conjectures.NoThreeInLine.DensityGain.CornerRows
import Conjectures.NoThreeInLine.DensityGain.CornerRegions

/-! Small proof terms for concatenating concrete angular blocks. Only the
four counts of each disjoint base block need to appear in the certificate. -/
namespace Wavefront.CornerRegions
open CornerScore BoxCover

theorem chunk {B : IntegerRay.Box} {N lo len : ℕ} (u : Four ℕ) (h : shortBlock B N lo len = u) :
    block B N lo len = u := (shortBlock_eq _ _ _ _).symm.trans h

theorem stitch {B : IntegerRay.Box} {N lo : ℕ} {u w : Four ℕ} (n m : ℕ)
    (hl : block B N lo n = u) (hr : block B N (lo+n) m = w) : block B N lo (n+m) = u.add w :=
  join_blocks hl hr

theorem from_blocks (b : Box) (n depth : ℕ) (hl : b.level ≤ 11)
    (hn : 0 < n) (hmax : n < 32769) {u : Four ℕ} (h : block (integerBox b) n 0 n = u)
    (hu : u.maxEntry ≤ RegionalWideScores.peak*n) : check leaf depth b = true :=
  from_score _ _ _ hl hn hmax (by rw [score_of_block h]; exact hu)

end Wavefront.CornerRegions
