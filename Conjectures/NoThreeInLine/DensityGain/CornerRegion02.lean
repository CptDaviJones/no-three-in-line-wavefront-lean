import Conjectures.NoThreeInLine.DensityGain.CornerCompact

namespace Wavefront.CornerRegions
open BoxCover


private theorem b1x0y4 : check leaf 1 ⟨1,0,4⟩ = true :=
  from_blocks _ 4 _ (by decide) (by decide) (by decide)
   (chunk ⟨8138029167314,27058988658961,15223211196638,49527961252018⟩ (by decide +kernel))
    (by decide)

private theorem b1x0y5 : check leaf 1 ⟨1,0,5⟩ = true :=
  from_blocks _ 6 _ (by decide) (by decide) (by decide)
   (chunk ⟨26950332199272,48624034469713,34517041455794,73858864977031⟩ (by decide +kernel))
    (by decide)

private theorem b1x1y4 : check leaf 1 ⟨1,1,4⟩ = true :=
  from_blocks _ 15 _ (by decide) (by decide) (by decide)
   (stitch 12 3
   (chunk ⟨63358048796514,96941059183683,103508309800799,154039280915031⟩ (by decide +kernel))
   (chunk ⟨17827597932835,36186660378109,12026677429339,34276824774754⟩ (by decide +kernel)))
    (by decide)

private theorem b2x2y10 : check leaf 0 ⟨2,2,10⟩ = true :=
  from_blocks _ 7 _ (by decide) (by decide) (by decide)
   (chunk ⟨54757092644778,74288406923281,64073055437736,88332167986517⟩ (by decide +kernel))
    (by decide)

private theorem b2x2y11 : check leaf 0 ⟨2,2,11⟩ = true :=
  from_blocks _ 10 _ (by decide) (by decide) (by decide)
   (chunk ⟨87230979991714,112032411671472,97198549147276,127466070624192⟩ (by decide +kernel))
    (by decide)

private theorem b2x3y10 : check leaf 0 ⟨2,3,10⟩ = true :=
  from_blocks _ 13 _ (by decide) (by decide) (by decide)
   (stitch 12 1
   (chunk ⟨120414888915708,139042719309883,135230972222496,157445728736563⟩ (by decide +kernel))
   (chunk ⟨5942075634541,8887051200702,5485926634314,8357731782786⟩ (by decide +kernel)))
    (by decide)

private theorem b2x3y11 : check leaf 0 ⟨2,3,11⟩ = true :=
  from_blocks _ 25 _ (by decide) (by decide) (by decide)
   (stitch 12 13
   (chunk ⟨130582568137743,129511602245856,155051595363383,155376446331963⟩ (by decide +kernel))
   (stitch 12 1
   (chunk ⟨123528010390282,152400192219768,120513031596171,153325322941686⟩ (by decide +kernel))
   (chunk ⟨4936114213722,7529909618817,4834676409057,7417371881992⟩ (by decide +kernel))))
    (by decide)

private theorem b1x1y5 : check leaf 1 ⟨1,1,5⟩ = true := combine _ 0 b2x2y10 b2x2y11 b2x3y10 b2x3y11

private theorem b0x0y2 : check leaf 2 ⟨0,0,2⟩ = true := combine _ 1 b1x0y4 b1x0y5 b1x1y4 b1x1y5

theorem root_0_2 : check leaf 2 (root 0 2) = true := b0x0y2

end Wavefront.CornerRegions
