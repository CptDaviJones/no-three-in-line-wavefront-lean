import Conjectures.NoThreeInLine.DensityGain.CornerCompact

namespace Wavefront.CornerRegions
open BoxCover


private theorem b1x2y2 : check leaf 3 ⟨1,2,2⟩ = true :=
  from_blocks _ 7 _ (by decide) (by decide) (by decide)
   (chunk ⟨28646360245132,51823829271676,51823829271676,81880420251070⟩ (by decide +kernel))
    (by decide)

private theorem b2x4y6 : check leaf 2 ⟨2,4,6⟩ = true :=
  from_blocks _ 5 _ (by decide) (by decide) (by decide)
   (chunk ⟨36882052824382,47456357382799,46885895670190,60444698741359⟩ (by decide +kernel))
    (by decide)

private theorem b2x4y7 : check leaf 2 ⟨2,4,7⟩ = true :=
  from_blocks _ 8 _ (by decide) (by decide) (by decide)
   (chunk ⟨64048520755575,84785156686438,77172956465690,101425916768791⟩ (by decide +kernel))
    (by decide)

private theorem b2x5y6 : check leaf 2 ⟨2,5,6⟩ = true :=
  from_blocks _ 10 _ (by decide) (by decide) (by decide)
   (chunk ⟨77777143129762,100284962115928,99074059587636,124219317376008⟩ (by decide +kernel))
    (by decide)

private theorem b2x5y7 : check leaf 2 ⟨2,5,7⟩ = true :=
  from_blocks _ 16 _ (by decide) (by decide) (by decide)
   (stitch 12 4
   (chunk ⟨92743291589648,117642693374657,113942444669365,141822908779435⟩ (by decide +kernel))
   (chunk ⟨58269018827399,60794997112631,58273538839691,60433177299270⟩ (by decide +kernel)))
    (by decide)

private theorem b1x2y3 : check leaf 3 ⟨1,2,3⟩ = true := combine _ 2 b2x4y6 b2x4y7 b2x5y6 b2x5y7

private theorem b1x3y2 : check leaf 3 ⟨1,3,2⟩ = true := check_of_pruning (by decide) _

private theorem b2x6y6 : check leaf 2 ⟨2,6,6⟩ = true :=
  from_blocks _ 19 _ (by decide) (by decide) (by decide)
   (stitch 12 7
   (chunk ⟨87634197414316,112786403421298,112786403421298,141026305391062⟩ (by decide +kernel))
   (chunk ⟨91863927415850,96236721442926,96236721442926,100617004127560⟩ (by decide +kernel)))
    (by decide)

private theorem b3x12y14 : check leaf 1 ⟨3,12,14⟩ = true :=
  from_blocks _ 15 _ (by decide) (by decide) (by decide)
   (stitch 12 3
   (chunk ⟨120202159927915,132994843182162,131933724178806,144894263500206⟩ (by decide +kernel))
   (chunk ⟨46847892043990,46247157951450,46720997315281,45994771933797⟩ (by decide +kernel)))
    (by decide)

private theorem b3x12y15 : check leaf 1 ⟨3,12,15⟩ = true :=
  from_blocks _ 19 _ (by decide) (by decide) (by decide)
   (stitch 12 7
   (chunk ⟨121951919314134,134422016792028,128494903098187,140947105950688⟩ (by decide +kernel))
   (chunk ⟨97826706701121,99078664744749,99874467270733,101382679300521⟩ (by decide +kernel)))
    (by decide)

private theorem b3x13y14 : check leaf 1 ⟨3,13,14⟩ = true :=
  from_blocks _ 24 _ (by decide) (by decide) (by decide)
   (stitch 12 12
   (chunk ⟨123427231633463,134055651264126,131492078792206,141901113803103⟩ (by decide +kernel))
   (chunk ⟨150817822650174,156164938377380,157862686686270,163569992097536⟩ (by decide +kernel)))
    (by decide)

private theorem b3x13y15 : check leaf 1 ⟨3,13,15⟩ = true :=
  from_blocks _ 37 _ (by decide) (by decide) (by decide)
   (stitch 24 13
   (stitch 12 12
   (chunk ⟨133088886409594,141409945325033,136201097524638,144312359550121⟩ (by decide +kernel))
   (chunk ⟨127270515157733,138421475835427,134178388109369,145410725501219⟩ (by decide +kernel)))
   (stitch 12 1
   (chunk ⟨160896905302160,162896534392737,165251438552091,167504080154891⟩ (by decide +kernel))
   (chunk ⟨13915793886291,14701689987171,12600663130798,13342083536574⟩ (by decide +kernel))))
    (by decide)

private theorem b2x6y7 : check leaf 2 ⟨2,6,7⟩ = true := combine _ 1 b3x12y14 b3x12y15 b3x13y14 b3x13y15

private theorem b2x7y6 : check leaf 2 ⟨2,7,6⟩ = true := check_of_pruning (by decide) _

private theorem b3x14y14 : check leaf 1 ⟨3,14,14⟩ = true :=
  from_blocks _ 50 _ (by decide) (by decide) (by decide)
   (stitch 24 26
   (stitch 12 12
   (chunk ⟨130719153834626,141769973321724,141769973321724,153000941784814⟩ (by decide +kernel))
   (chunk ⟨134962997930522,136705143104466,136705143104466,137661159625316⟩ (by decide +kernel)))
   (stitch 12 14
   (chunk ⟨126277113797714,138257007441119,138257007441119,150500809153914⟩ (by decide +kernel))
   (stitch 12 2
   (chunk ⟨160182586482682,162478947731352,162478947731352,165903529041570⟩ (by decide +kernel))
   (chunk ⟨30371804128658,30037717973513,30037717973513,29067293631876⟩ (by decide +kernel)))))
    (by decide)

set_option maxHeartbeats 8000000 in
private theorem b3x14y15 : check leaf 1 ⟨3,14,15⟩ = true :=
  from_blocks _ 119 _ (by decide) (by decide) (by decide)
   (stitch 60 59
   (stitch 24 36
   (stitch 12 12
   (chunk ⟨143689005599125,153954271534578,151358741151744,161784835429469⟩ (by decide +kernel))
   (chunk ⟨145532338086660,154211121480625,138904372328500,147022904723480⟩ (by decide +kernel)))
   (stitch 12 24
   (chunk ⟨141847811833326,137248919357584,140473146669478,135090246337608⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨131514972109730,130948488304906,133109326486250,131824751135877⟩ (by decide +kernel))
   (chunk ⟨132507739048069,145565419423009,135522815099752,147528197068707⟩ (by decide +kernel)))))
   (stitch 24 35
   (stitch 12 12
   (chunk ⟨129736647605188,141854394814580,141837050539668,154715220492220⟩ (by decide +kernel))
   (chunk ⟨135742545206544,144858381205334,146644490347051,156079575343689⟩ (by decide +kernel)))
   (stitch 12 23
   (chunk ⟨149424323932294,155516262911401,157347135051819,163452337875217⟩ (by decide +kernel))
   (stitch 12 11
   (chunk ⟨163745916623538,161285544108424,164723670092934,166376435950352⟩ (by decide +kernel))
   (chunk ⟨153343855459323,155322515277008,151447755538433,153325861062098⟩ (by decide +kernel))))))
    (by decide)

private theorem b3x15y14 : check leaf 1 ⟨3,15,14⟩ = true := check_of_pruning (by decide) _

set_option maxHeartbeats 8000000 in
private theorem b4x30y30 : check leaf 0 ⟨4,30,30⟩ = true :=
  from_blocks _ 83 _ (by decide) (by decide) (by decide)
   (stitch 36 47
   (stitch 12 24
   (chunk ⟨154299162919744,156853201730171,156853201730171,159385095303606⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨141988390932546,139336442618366,139336442618366,136447723221946⟩ (by decide +kernel))
   (chunk ⟨131801887662892,132091630071729,132091630071729,132214255527920⟩ (by decide +kernel))))
   (stitch 24 23
   (stitch 12 12
   (chunk ⟨145541668954926,151239209464926,151239209464926,156646427097390⟩ (by decide +kernel))
   (chunk ⟨147019716197736,151571766114559,151571766114559,156350117035438⟩ (by decide +kernel)))
   (stitch 12 11
   (chunk ⟨159833833906206,161467116265414,161467116265414,164196610336078⟩ (by decide +kernel))
   (chunk ⟨153212360010154,152935958632380,152935958632380,153164789015038⟩ (by decide +kernel)))))
    (by decide)

set_option maxHeartbeats 8000000 in
private theorem b4x30y31 : check leaf 0 ⟨4,30,31⟩ = true :=
  from_blocks _ 99 _ (by decide) (by decide) (by decide)
   (stitch 48 51
   (stitch 24 24
   (stitch 12 12
   (chunk ⟨160039039511036,162660698343134,153060958365026,155499118453316⟩ (by decide +kernel))
   (chunk ⟨143313974153769,138905847536450,140358452339848,135667910307233⟩ (by decide +kernel)))
   (stitch 12 12
   (chunk ⟨133178761378441,132584214005130,133205029394372,132447419196101⟩ (by decide +kernel))
   (chunk ⟨139683730949729,141236033998133,140569553744784,141907596429548⟩ (by decide +kernel))))
   (stitch 24 27
   (stitch 12 12
   (chunk ⟨149227060891407,156453869082547,155159941398692,162054074279966⟩ (by decide +kernel))
   (chunk ⟨151799949736993,156119914602164,156367082503952,161037194877101⟩ (by decide +kernel)))
   (stitch 12 15
   (chunk ⟨160783197943734,162763385720217,163115386191103,165113423657343⟩ (by decide +kernel))
   (stitch 12 3
   (chunk ⟨165344030088325,164692746790127,165623118390123,167029960236930⟩ (by decide +kernel))
   (chunk ⟨42322603821206,42770321485875,41531445596354,41848663941258⟩ (by decide +kernel))))))
    (by decide)

private theorem b4x31y30 : check leaf 0 ⟨4,31,30⟩ = true := check_of_pruning (by decide) _

set_option maxHeartbeats 8000000 in
private theorem b4x31y31 : check leaf 0 ⟨4,31,31⟩ = true :=
  from_blocks _ 108 _ (by decide) (by decide) (by decide)
   (stitch 48 60
   (stitch 24 24
   (stitch 12 12
   (chunk ⟨166909280823900,157493715965230,157493715965230,147663123120128⟩ (by decide +kernel))
   (chunk ⟨140312838321730,136384242498337,136384242498337,132147553763328⟩ (by decide +kernel)))
   (stitch 12 12
   (chunk ⟨133345768214270,132835607095167,132835607095167,132147553763328⟩ (by decide +kernel))
   (chunk ⟨133053804762890,133857016680022,133857016680022,134399250150796⟩ (by decide +kernel))))
   (stitch 24 36
   (stitch 12 12
   (chunk ⟨156857975636068,161313944163614,161313944163614,165498763893148⟩ (by decide +kernel))
   (chunk ⟨153758178288206,158450598767493,158450598767493,163626687607900⟩ (by decide +kernel)))
   (stitch 12 24
   (chunk ⟨159876717866256,163782636372040,163782636372040,167565784037704⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨162653695887482,164304551337919,164304551337919,165810429860732⟩ (by decide +kernel))
   (chunk ⟨167526176748168,166804959211276,166804959211276,168585006541126⟩ (by decide +kernel))))))
    (by decide)

private theorem b3x15y15 : check leaf 1 ⟨3,15,15⟩ = true := combine _ 0 b4x30y30 b4x30y31 b4x31y30 b4x31y31

private theorem b2x7y7 : check leaf 2 ⟨2,7,7⟩ = true := combine _ 1 b3x14y14 b3x14y15 b3x15y14 b3x15y15

private theorem b1x3y3 : check leaf 3 ⟨1,3,3⟩ = true := combine _ 2 b2x6y6 b2x6y7 b2x7y6 b2x7y7

private theorem b0x1y1 : check leaf 4 ⟨0,1,1⟩ = true := combine _ 3 b1x2y2 b1x2y3 b1x3y2 b1x3y3

theorem root_1_1 : check leaf 4 (root 1 1) = true := b0x1y1

end Wavefront.CornerRegions
