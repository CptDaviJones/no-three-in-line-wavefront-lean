import Conjectures.NoThreeInLine.DensityGain.CornerCompact

namespace Wavefront.CornerRegions
open BoxCover


private theorem b1x0y2 : check leaf 0 ⟨1,0,2⟩ = true :=
  from_blocks _ 2 _ (by decide) (by decide) (by decide)
   (chunk ⟨2296903521204,7025626243780,6761118629969,19341900107193⟩ (by decide +kernel))
    (by decide)

private theorem b1x0y3 : check leaf 0 ⟨1,0,3⟩ = true :=
  from_blocks _ 3 _ (by decide) (by decide) (by decide)
   (chunk ⟨4737146403444,11794264416929,9394824598352,30588995367685⟩ (by decide +kernel))
    (by decide)

private theorem b1x1y2 : check leaf 0 ⟨1,1,2⟩ = true :=
  from_blocks _ 4 _ (by decide) (by decide) (by decide)
   (chunk ⟨6225670409462,16444225933088,13339053855370,43415133581254⟩ (by decide +kernel))
    (by decide)

private theorem b1x1y3 : check leaf 0 ⟨1,1,3⟩ = true :=
  from_blocks _ 6 _ (by decide) (by decide) (by decide)
   (chunk ⟨19051293237386,43152258962971,31552294192785,70719000584090⟩ (by decide +kernel))
    (by decide)

private theorem b0x0y1 : check leaf 1 ⟨0,0,1⟩ = true := combine _ 0 b1x0y2 b1x0y3 b1x1y2 b1x1y3

theorem root_0_1 : check leaf 1 (root 0 1) = true := b0x0y1

end Wavefront.CornerRegions
