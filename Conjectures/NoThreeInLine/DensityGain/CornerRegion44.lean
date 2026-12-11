import Conjectures.NoThreeInLine.DensityGain.CornerCompact

namespace Wavefront.CornerRegions
open BoxCover


private theorem b2x16y16 : check leaf 0 ⟨2,16,16⟩ = true :=
  from_blocks _ 40 _ (by decide) (by decide) (by decide)
   (stitch 24 16
   (stitch 12 12
   (chunk ⟨138175057751626,144648644561624,144648644561624,150622561790784⟩ (by decide +kernel))
   (chunk ⟨170837231959750,173577456061130,173577456061130,177754928820846⟩ (by decide +kernel)))
   (stitch 12 4
   (chunk ⟨160150532108646,149588759362230,149588759362230,140724158154480⟩ (by decide +kernel))
   (chunk ⟨40894055213552,38271530415707,38271530415707,34446856174880⟩ (by decide +kernel))))
    (by decide)

private theorem b2x16y17 : check leaf 0 ⟨2,16,17⟩ = true :=
  from_blocks _ 35 _ (by decide) (by decide) (by decide)
   (stitch 12 23
   (chunk ⟨146325301599319,153904918556682,156527967993913,165614613895484⟩ (by decide +kernel))
   (stitch 12 11
   (chunk ⟨176434296399465,167866508220570,170790531856278,164144039333015⟩ (by decide +kernel))
   (chunk ⟨123246707651662,117670237375035,116471335314500,110263575435325⟩ (by decide +kernel))))
    (by decide)

private theorem b2x17y16 : check leaf 0 ⟨2,17,16⟩ = true := check_of_pruning (by decide) _

private theorem b2x17y17 : check leaf 0 ⟨2,17,17⟩ = true :=
  from_blocks _ 28 _ (by decide) (by decide) (by decide)
   (stitch 12 16
   (chunk ⟨161552510047556,170585422610888,170585422610888,181149990681660⟩ (by decide +kernel))
   (stitch 12 4
   (chunk ⟨156989193220060,146716253776385,146716253776385,139402499882650⟩ (by decide +kernel))
   (chunk ⟨36776031706230,36682438703773,36682438703773,34192285628462⟩ (by decide +kernel))))
    (by decide)

private theorem b1x8y8 : check leaf 1 ⟨1,8,8⟩ = true := combine _ 0 b2x16y16 b2x16y17 b2x17y16 b2x17y17

private theorem b2x16y18 : check leaf 0 ⟨2,16,18⟩ = true :=
  from_blocks _ 33 _ (by decide) (by decide) (by decide)
   (stitch 12 21
   (chunk ⟨160206216820123,166083157339579,173163481320546,181603956700155⟩ (by decide +kernel))
   (stitch 12 9
   (chunk ⟨170556774147075,157500565597821,163535692564548,153272074855111⟩ (by decide +kernel))
   (chunk ⟨89493965741894,91087666826080,83683153143959,82622211852124⟩ (by decide +kernel))))
    (by decide)

private theorem b2x16y19 : check leaf 0 ⟨2,16,19⟩ = true :=
  from_blocks _ 53 _ (by decide) (by decide) (by decide)
   (stitch 24 29
   (stitch 12 12
   (chunk ⟨172748748000248,178120492666251,184393780026479,192729065537879⟩ (by decide +kernel))
   (chunk ⟨186512868618095,184031304755940,186424367062798,188185728779609⟩ (by decide +kernel)))
   (stitch 12 17
   (chunk ⟨157479984675076,142263952394209,150164433125993,138085328466980⟩ (by decide +kernel))
   (stitch 12 5
   (chunk ⟨115621918029625,120299982534310,108555129371297,109784125536474⟩ (by decide +kernel))
   (chunk ⟨43458918629226,41483089518831,43894393143683,42729836901488⟩ (by decide +kernel)))))
    (by decide)

private theorem b2x17y18 : check leaf 0 ⟨2,17,18⟩ = true :=
  from_blocks _ 28 _ (by decide) (by decide) (by decide)
   (stitch 12 16
   (chunk ⟨174296026312190,177910330047569,181052139820645,187965384692439⟩ (by decide +kernel))
   (stitch 12 4
   (chunk ⟨147017492774880,139618960849321,139040909513083,132299602030874⟩ (by decide +kernel))
   (chunk ⟨35475336620262,35265210434692,35225832986671,34420675172320⟩ (by decide +kernel))))
    (by decide)

private theorem b2x17y19 : check leaf 0 ⟨2,17,19⟩ = true :=
  from_blocks _ 39 _ (by decide) (by decide) (by decide)
   (stitch 24 15
   (stitch 12 12
   (chunk ⟨182492053937780,193758806319988,195132713395852,210256074511337⟩ (by decide +kernel))
   (chunk ⟨165332243643838,150545293753466,155808249919762,146235175562507⟩ (by decide +kernel)))
   (stitch 12 3
   (chunk ⟨123995796960006,123784744398289,119522072561838,116483164493169⟩ (by decide +kernel))
   (chunk ⟨24636313784114,22677768416221,25286898700293,23662388559388⟩ (by decide +kernel))))
    (by decide)

private theorem b1x8y9 : check leaf 1 ⟨1,8,9⟩ = true := combine _ 0 b2x16y18 b2x16y19 b2x17y18 b2x17y19

private theorem b1x9y8 : check leaf 1 ⟨1,9,8⟩ = true := check_of_pruning (by decide) _

private theorem b2x18y18 : check leaf 0 ⟨2,18,18⟩ = true :=
  from_blocks _ 30 _ (by decide) (by decide) (by decide)
   (stitch 12 18
   (chunk ⟨182820780125418,188202117256169,188202117256169,198265431481914⟩ (by decide +kernel))
   (stitch 12 6
   (chunk ⟨143642655866318,134317719056642,134317719056642,127108965422040⟩ (by decide +kernel))
   (chunk ⟨55763553743146,55274005105337,55274005105337,54040470722680⟩ (by decide +kernel))))
    (by decide)

private theorem b2x18y19 : check leaf 0 ⟨2,18,19⟩ = true :=
  from_blocks _ 38 _ (by decide) (by decide) (by decide)
   (stitch 24 14
   (stitch 12 12
   (chunk ⟨198546841084889,208134850012413,207575268951872,222710721497066⟩ (by decide +kernel))
   (chunk ⟨150412143732995,136540139771989,139177300489771,130298905331608⟩ (by decide +kernel)))
   (stitch 12 2
   (chunk ⟨119271542902256,119494809912654,118632801785552,115255740797601⟩ (by decide +kernel))
   (chunk ⟨14835401599581,14876100383773,15549272044257,14519534593745⟩ (by decide +kernel))))
    (by decide)

private theorem b2x19y18 : check leaf 0 ⟨2,19,18⟩ = true := check_of_pruning (by decide) _

private theorem b2x19y19 : check leaf 0 ⟨2,19,19⟩ = true :=
  from_blocks _ 55 _ (by decide) (by decide) (by decide)
   (stitch 24 31
   (stitch 12 12
   (chunk ⟨214746377941450,231996094675033,231996094675033,255289297039816⟩ (by decide +kernel))
   (chunk ⟨186380147148140,165043777355651,165043777355651,152249807610974⟩ (by decide +kernel)))
   (stitch 12 19
   (chunk ⟨125379754925606,122066157213523,122066157213523,120187935582928⟩ (by decide +kernel))
   (stitch 12 7
   (chunk ⟨119555127773554,120690133848489,120690133848489,117982811523496⟩ (by decide +kernel))
   (chunk ⟨54369343929904,56686214718505,56686214718505,54076752159192⟩ (by decide +kernel)))))
    (by decide)

private theorem b1x9y9 : check leaf 1 ⟨1,9,9⟩ = true := combine _ 0 b2x18y18 b2x18y19 b2x19y18 b2x19y19

private theorem b0x4y4 : check leaf 2 ⟨0,4,4⟩ = true := combine _ 1 b1x8y8 b1x8y9 b1x9y8 b1x9y9

theorem root_4_4 : check leaf 2 (root 4 4) = true := b0x4y4

end Wavefront.CornerRegions
