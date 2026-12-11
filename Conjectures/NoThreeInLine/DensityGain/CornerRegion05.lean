import Conjectures.NoThreeInLine.DensityGain.CornerCompact

namespace Wavefront.CornerRegions
open BoxCover


private theorem b1x0y10 : check leaf 1 ⟨1,0,10⟩ = true :=
  from_blocks _ 23 _ (by decide) (by decide) (by decide)
   (stitch 12 11
   (chunk ⟨198360587229940,258165323562120,184727885272403,236566705424540⟩ (by decide +kernel))
   (chunk ⟨7891889086096,29573746500930,6351003215573,23551496627560⟩ (by decide +kernel)))
    (by decide)

private theorem b1x0y11 : check leaf 1 ⟨1,0,11⟩ = true :=
  from_blocks _ 11 _ (by decide) (by decide) (by decide)
   (chunk ⟨108106206406468,135155920632576,90545205860742,113401411881921⟩ (by decide +kernel))
    (by decide)

private theorem b2x2y20 : check leaf 0 ⟨2,2,20⟩ = true :=
  from_blocks _ 20 _ (by decide) (by decide) (by decide)
   (stitch 12 8
   (chunk ⟨219936147331180,220466725187203,213950735045744,216758470767225⟩ (by decide +kernel))
   (chunk ⟨18996702571880,29014523783564,15791850819797,24611229414424⟩ (by decide +kernel)))
    (by decide)

private theorem b2x2y21 : check leaf 0 ⟨2,2,21⟩ = true :=
  from_blocks _ 17 _ (by decide) (by decide) (by decide)
   (stitch 12 5
   (chunk ⟨190292911204000,197098929909376,176608110767935,187120725261101⟩ (by decide +kernel))
   (chunk ⟨10078175359308,13846046925769,7544841235238,10813172876947⟩ (by decide +kernel)))
    (by decide)

private theorem b2x3y20 : check leaf 0 ⟨2,3,20⟩ = true :=
  from_blocks _ 48 _ (by decide) (by decide) (by decide)
   (stitch 24 24
   (stitch 12 12
   (chunk ⟨360947839652173,319494687406449,368259731836574,338788744300207⟩ (by decide +kernel))
   (chunk ⟨146437527269070,173085002467908,124421877437892,145281970863029⟩ (by decide +kernel)))
   (stitch 12 12
   (chunk ⟨52777961075516,67211325483222,45188064213815,57164723149585⟩ (by decide +kernel))
   (chunk ⟨37771850793514,51461597767072,30194513878129,40523524794458⟩ (by decide +kernel))))
    (by decide)

private theorem b2x3y21 : check leaf 0 ⟨2,3,21⟩ = true :=
  from_blocks _ 25 _ (by decide) (by decide) (by decide)
   (stitch 12 13
   (chunk ⟨261643198568001,256681457335548,256377506462595,253590644716471⟩ (by decide +kernel))
   (stitch 12 1
   (chunk ⟨39936198769413,53240409103449,32111647196259,42597124408969⟩ (by decide +kernel))
   (chunk ⟨3093287108672,3386617499800,1814452510065,2155501561365⟩ (by decide +kernel))))
    (by decide)

private theorem b1x1y10 : check leaf 1 ⟨1,1,10⟩ = true := combine _ 0 b2x2y20 b2x2y21 b2x3y20 b2x3y21

private theorem b2x2y22 : check leaf 0 ⟨2,2,22⟩ = true :=
  from_blocks _ 12 _ (by decide) (by decide) (by decide)
   (chunk ⟨139534706925139,151853858235883,126831831521702,139049456770919⟩ (by decide +kernel))
    (by decide)

private theorem b2x2y23 : check leaf 0 ⟨2,2,23⟩ = true :=
  from_blocks _ 8 _ (by decide) (by decide) (by decide)
   (chunk ⟨96242828555684,99688308017209,89328308774455,92788296126342⟩ (by decide +kernel))
    (by decide)

private theorem b2x3y22 : check leaf 0 ⟨2,3,22⟩ = true :=
  from_blocks _ 14 _ (by decide) (by decide) (by decide)
   (stitch 12 2
   (chunk ⟨165022019182119,170213615802620,158025836452205,163866024759012⟩ (by decide +kernel))
   (chunk ⟨4104701166207,5319844824867,2646042166829,3850478177282⟩ (by decide +kernel)))
    (by decide)

private theorem b2x3y23 : check leaf 0 ⟨2,3,23⟩ = true :=
  from_blocks _ 10 _ (by decide) (by decide) (by decide)
   (chunk ⟨116429763160140,125963079392520,108871065179641,117539573389589⟩ (by decide +kernel))
    (by decide)

private theorem b1x1y11 : check leaf 1 ⟨1,1,11⟩ = true := combine _ 0 b2x2y22 b2x2y23 b2x3y22 b2x3y23

private theorem b0x0y5 : check leaf 2 ⟨0,0,5⟩ = true := combine _ 1 b1x0y10 b1x0y11 b1x1y10 b1x1y11

theorem root_0_5 : check leaf 2 (root 0 5) = true := b0x0y5

end Wavefront.CornerRegions
