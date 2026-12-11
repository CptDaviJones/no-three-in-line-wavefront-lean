import Conjectures.NoThreeInLine.DensityGain.CornerCompact

namespace Wavefront.CornerRegions
open BoxCover


private theorem b0x0y0 : check leaf 0 ⟨0,0,0⟩ = true :=
  from_blocks _ 3 _ (by decide) (by decide) (by decide)
   (chunk ⟨297470356488,1253326860178,1253326860178,19786202104712⟩ (by decide +kernel))
    (by decide)

theorem root_0_0 : check leaf 0 (root 0 0) = true := b0x0y0

end Wavefront.CornerRegions
