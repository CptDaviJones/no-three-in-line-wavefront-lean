import Conjectures.NoThreeInLine.DensityGain.CornerCompact

namespace Wavefront.CornerRegions
open BoxCover


set_option maxHeartbeats 8000000 in
private theorem b3x16y16 : check leaf 1 ⟨3,16,16⟩ = true :=
  from_blocks _ 70 _ (by decide) (by decide) (by decide)
   (stitch 36 34
   (stitch 12 24
   (chunk ⟨132901320523776,119195763342904,119195763342904,96470540135536⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨132147553763328,127280354233115,127280354233115,117676204529206⟩ (by decide +kernel))
   (chunk ⟨147397865281916,146144997392136,146144997392136,140164675228054⟩ (by decide +kernel))))
   (stitch 12 22
   (chunk ⟨168850516435124,178327939290780,178327939290780,184242950217798⟩ (by decide +kernel))
   (stitch 12 10
   (chunk ⟨170697077234728,174561620844125,174561620844125,178273131998860⟩ (by decide +kernel))
   (chunk ⟨140782130820790,143561675013087,143561675013087,144150130107318⟩ (by decide +kernel)))))
    (by decide)

private theorem b3x16y17 : check leaf 1 ⟨3,16,17⟩ = true :=
  from_blocks _ 51 _ (by decide) (by decide) (by decide)
   (stitch 24 27
   (stitch 12 12
   (chunk ⟨120959843345677,101159963298330,125505532177090,100195421556687⟩ (by decide +kernel))
   (chunk ⟨132233904811310,130591650174833,128950788738973,124701984425082⟩ (by decide +kernel)))
   (stitch 12 15
   (chunk ⟨175904797457166,185941677243803,175949511240955,184003516438042⟩ (by decide +kernel))
   (stitch 12 3
   (chunk ⟨173849660729054,177554877033808,176509986738737,181421541996895⟩ (by decide +kernel))
   (chunk ⟨42959813063339,43539857119794,43145949208996,43441568495739⟩ (by decide +kernel)))))
    (by decide)

private theorem b3x17y16 : check leaf 1 ⟨3,17,16⟩ = true := check_of_pruning (by decide) _

private theorem b3x17y17 : check leaf 1 ⟨3,17,17⟩ = true :=
  from_blocks _ 29 _ (by decide) (by decide) (by decide)
   (stitch 12 17
   (chunk ⟨111283819781198,108983091777769,108983091777769,104388839811988⟩ (by decide +kernel))
   (stitch 12 5
   (chunk ⟨182932456623100,184641314202747,184641314202747,186301331270756⟩ (by decide +kernel))
   (chunk ⟨74468380692124,76090661324989,76090661324989,76390410641846⟩ (by decide +kernel))))
    (by decide)

private theorem b2x8y8 : check leaf 2 ⟨2,8,8⟩ = true := combine _ 1 b3x16y16 b3x16y17 b3x17y16 b3x17y17

private theorem b3x16y18 : check leaf 1 ⟨3,16,18⟩ = true :=
  from_blocks _ 58 _ (by decide) (by decide) (by decide)
   (stitch 24 34
   (stitch 12 12
   (chunk ⟨124963115086318,99685914140959,132316719286421,102686617040838⟩ (by decide +kernel))
   (chunk ⟨121450569144155,121217592779046,121433842679421,117824833526434⟩ (by decide +kernel)))
   (stitch 12 22
   (chunk ⟨161852103683506,167892363766022,155802460899346,160811516385850⟩ (by decide +kernel))
   (stitch 12 10
   (chunk ⟨179963255176309,185224494200739,183050762535289,190319809290824⟩ (by decide +kernel))
   (chunk ⟨144813895282590,146743894868487,147201967737829,148442613112736⟩ (by decide +kernel)))))
    (by decide)

set_option maxHeartbeats 8000000 in
private theorem b3x16y19 : check leaf 1 ⟨3,16,19⟩ = true :=
  from_blocks _ 75 _ (by decide) (by decide) (by decide)
   (stitch 36 39
   (stitch 12 24
   (chunk ⟨131355635613696,101346968223970,138529338294272,103675836260578⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨121606239089432,117348549358360,124987329335876,119243203684461⟩ (by decide +kernel))
   (chunk ⟨126562145558334,125756093297210,126410625295782,123227505090802⟩ (by decide +kernel))))
   (stitch 24 15
   (stitch 12 12
   (chunk ⟨166495146095395,173454668481177,159151627251812,165890589832724⟩ (by decide +kernel))
   (chunk ⟨182055399928295,187527278761570,183758096050138,190193491606073⟩ (by decide +kernel)))
   (stitch 12 3
   (chunk ⟨178893504745150,179486849382498,180904177086536,183524828648570⟩ (by decide +kernel))
   (chunk ⟨42298048261128,42684108362251,42205610975160,42574713230772⟩ (by decide +kernel)))))
    (by decide)

private theorem b3x17y18 : check leaf 1 ⟨3,17,18⟩ = true :=
  from_blocks _ 29 _ (by decide) (by decide) (by decide)
   (stitch 12 17
   (chunk ⟨108991346550322,104379773461821,110510834505413,103909876801034⟩ (by decide +kernel))
   (stitch 12 5
   (chunk ⟨184502198021513,186775200487267,182798576938364,184804748539715⟩ (by decide +kernel))
   (chunk ⟨75238744851526,76531250812166,76377652911731,77570574389499⟩ (by decide +kernel))))
    (by decide)

private theorem b3x17y19 : check leaf 1 ⟨3,17,19⟩ = true :=
  from_blocks _ 29 _ (by decide) (by decide) (by decide)
   (stitch 12 17
   (chunk ⟨110597902007189,103722819302114,114473781236193,105293742515538⟩ (by decide +kernel))
   (stitch 12 5
   (chunk ⟨182068035423004,185997190566784,178145356750963,181927369188294⟩ (by decide +kernel))
   (chunk ⟨76853804647683,76931995128664,77089328371385,77722135998285⟩ (by decide +kernel))))
    (by decide)

private theorem b2x8y9 : check leaf 2 ⟨2,8,9⟩ = true := combine _ 1 b3x16y18 b3x16y19 b3x17y18 b3x17y19

private theorem b2x9y8 : check leaf 2 ⟨2,9,8⟩ = true := check_of_pruning (by decide) _

private theorem b2x9y9 : check leaf 2 ⟨2,9,9⟩ = true :=
  from_blocks _ 38 _ (by decide) (by decide) (by decide)
   (stitch 24 14
   (stitch 12 12
   (chunk ⟨100461685119498,103448346876701,103448346876701,101037840142858⟩ (by decide +kernel))
   (chunk ⟨156281327097038,148160985201201,148160985201201,137047569930124⟩ (by decide +kernel)))
   (stitch 12 2
   (chunk ⟨197119137899558,198821644374082,198821644374082,204153354186182⟩ (by decide +kernel))
   (chunk ⟨29140130121180,30436479453037,30436479453037,30817868601278⟩ (by decide +kernel))))
    (by decide)

private theorem b1x4y4 : check leaf 3 ⟨1,4,4⟩ = true := combine _ 2 b2x8y8 b2x8y9 b2x9y8 b2x9y9

set_option maxHeartbeats 8000000 in
private theorem b3x16y20 : check leaf 1 ⟨3,16,20⟩ = true :=
  from_blocks _ 106 _ (by decide) (by decide) (by decide)
   (stitch 48 58
   (stitch 24 24
   (stitch 12 12
   (chunk ⟨139952314646528,100222234998403,147860205076480,102291885643395⟩ (by decide +kernel))
   (chunk ⟨125551711830481,119581153640913,128983942521408,121193597861918⟩ (by decide +kernel)))
   (stitch 12 12
   (chunk ⟨124261257999872,118476501299184,125863149191066,119856655821012⟩ (by decide +kernel))
   (chunk ⟨124920190236118,122227381563434,126834466529773,124044685631550⟩ (by decide +kernel))))
   (stitch 24 34
   (stitch 12 12
   (chunk ⟨141397613703013,146631919274072,137921671573094,140457674742517⟩ (by decide +kernel))
   (chunk ⟨175802429971236,182692580646829,170352536402466,175782785842224⟩ (by decide +kernel)))
   (stitch 12 22
   (chunk ⟨183762471013197,187792563232680,184698377927077,189307746697759⟩ (by decide +kernel))
   (stitch 12 10
   (chunk ⟨185096127645880,183693210251105,186182377266071,189401129131562⟩ (by decide +kernel))
   (chunk ⟨142658510457083,144744563126059,142496684118363,144586012073900⟩ (by decide +kernel))))))
    (by decide)

private theorem b4x32y42 : check leaf 0 ⟨4,32,42⟩ = true :=
  from_blocks _ 59 _ (by decide) (by decide) (by decide)
   (stitch 24 35
   (stitch 12 12
   (chunk ⟨132829666824929,118565080259505,134801830382096,119623139234528⟩ (by decide +kernel))
   (chunk ⟨126589223731318,123951983055947,127536436177788,124935530798836⟩ (by decide +kernel)))
   (stitch 12 23
   (chunk ⟨142516418077626,143466368342180,140968653484802,141766505730988⟩ (by decide +kernel))
   (stitch 12 11
   (chunk ⟨184220925859795,186406055934065,184148147204581,185984579476893⟩ (by decide +kernel))
   (chunk ⟨165394835441419,166023753689326,164982856545200,166319640187065⟩ (by decide +kernel)))))
    (by decide)

private theorem b4x32y43 : check leaf 0 ⟨4,32,43⟩ = true :=
  from_blocks _ 63 _ (by decide) (by decide) (by decide)
   (stitch 36 27
   (stitch 12 24
   (chunk ⟨134992696092736,119551077389077,136791910814344,120412704660829⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨127303627566439,124031334598595,128497926542738,125269267782101⟩ (by decide +kernel))
   (chunk ⟨134828991595853,136181121717253,133496097060756,134749405105629⟩ (by decide +kernel))))
   (stitch 12 15
   (chunk ⟨178323785834751,178733662001014,177900309347403,177577162815928⟩ (by decide +kernel))
   (stitch 12 3
   (chunk ⟨185363778464644,186313419200321,184447198670994,186511966672994⟩ (by decide +kernel))
   (chunk ⟨42332190015376,42591763004429,42322297010034,42577296926220⟩ (by decide +kernel)))))
    (by decide)

private theorem b4x33y42 : check leaf 0 ⟨4,33,42⟩ = true :=
  from_blocks _ 32 _ (by decide) (by decide) (by decide)
   (stitch 12 20
   (chunk ⟨120541541487714,114981031803354,122071307739830,116088418386416⟩ (by decide +kernel))
   (stitch 12 8
   (chunk ⟨162141987408989,162700175861496,160633021715453,160932669406312⟩ (by decide +kernel))
   (chunk ⟨125361680604375,125682064422831,125207774222176,126051280055398⟩ (by decide +kernel))))
    (by decide)

private theorem b4x33y43 : check leaf 0 ⟨4,33,43⟩ = true :=
  from_blocks _ 32 _ (by decide) (by decide) (by decide)
   (stitch 12 20
   (chunk ⟨122040869606222,116009251808436,123590697892160,117145453099099⟩ (by decide +kernel))
   (stitch 12 8
   (chunk ⟨160486914841601,161075870439454,158995051336307,159168126565629⟩ (by decide +kernel))
   (chunk ⟨125389849081801,126029015592468,125057411589663,126257319995181⟩ (by decide +kernel))))
    (by decide)

private theorem b3x16y21 : check leaf 1 ⟨3,16,21⟩ = true := combine _ 0 b4x32y42 b4x32y43 b4x33y42 b4x33y43

private theorem b3x17y20 : check leaf 1 ⟨3,17,20⟩ = true :=
  from_blocks _ 29 _ (by decide) (by decide) (by decide)
   (stitch 12 17
   (chunk ⟨113422324052173,106353594215056,117038880906340,108241547438857⟩ (by decide +kernel))
   (stitch 12 5
   (chunk ⟨178156630452568,181261191123940,174576588690582,176967487257226⟩ (by decide +kernel))
   (chunk ⟨77886766620586,77173164036811,77519130733523,78364638081631⟩ (by decide +kernel))))
    (by decide)

private theorem b3x17y21 : check leaf 1 ⟨3,17,21⟩ = true :=
  from_blocks _ 28 _ (by decide) (by decide) (by decide)
   (stitch 12 16
   (chunk ⟨116799101813571,109569714158122,120317053899386,111640587324641⟩ (by decide +kernel))
   (stitch 12 4
   (chunk ⟨177747567797131,180154656915631,174337301045357,176118333385789⟩ (by decide +kernel))
   (chunk ⟨62116324693430,61421707504093,61139291381108,62407213069528⟩ (by decide +kernel))))
    (by decide)

private theorem b2x8y10 : check leaf 2 ⟨2,8,10⟩ = true := combine _ 1 b3x16y20 b3x16y21 b3x17y20 b3x17y21

set_option maxHeartbeats 8000000 in
private theorem b3x16y22 : check leaf 1 ⟨3,16,22⟩ = true :=
  from_blocks _ 189 _ (by decide) (by decide) (by decide)
   (stitch 96 93
   (stitch 48 48
   (stitch 24 24
   (stitch 12 12
   (chunk ⟨158716221456384,100731596227970,167823296954368,102152905868674⟩ (by decide +kernel))
   (chunk ⟨137877731321916,119714505509312,139563405491323,118718759128226⟩ (by decide +kernel)))
   (stitch 12 12
   (chunk ⟨131034384366534,120668855037038,131567704850760,120798844649844⟩ (by decide +kernel))
   (chunk ⟨128793979097242,120817932666080,130862751448428,123107099044323⟩ (by decide +kernel))))
   (stitch 24 24
   (stitch 12 12
   (chunk ⟨127581614786844,121904304021474,130621678852620,124759150375122⟩ (by decide +kernel))
   (chunk ⟨128827903368116,122239553519721,132774312581219,125747578634034⟩ (by decide +kernel)))
   (stitch 12 12
   (chunk ⟨124609730957886,130173286283040,124193034299286,129820383145289⟩ (by decide +kernel))
   (chunk ⟨126657026315403,129230797970960,124465176729290,127937083608377⟩ (by decide +kernel)))))
   (stitch 48 45
   (stitch 24 24
   (stitch 12 12
   (chunk ⟨141182512755513,140804009428137,136861256243182,136576530218595⟩ (by decide +kernel))
   (chunk ⟨162611617624799,159215173809863,159869736957456,153880374163769⟩ (by decide +kernel)))
   (stitch 12 12
   (chunk ⟨179504058874724,176671283338157,177957771117219,174936222928114⟩ (by decide +kernel))
   (chunk ⟨184828748121549,187596443826464,187568100380045,188085965255194⟩ (by decide +kernel))))
   (stitch 24 21
   (stitch 12 12
   (chunk ⟨186755115573683,190936055539129,187639987687200,189932747139995⟩ (by decide +kernel))
   (chunk ⟨184778463308851,188103651706346,178883121869778,183983863765006⟩ (by decide +kernel)))
   (stitch 12 9
   (chunk ⟨179343212108533,176495305269926,174108598056145,178562151367479⟩ (by decide +kernel))
   (chunk ⟨125554776340681,126502311499035,125301208891315,130743391453039⟩ (by decide +kernel))))))
    (by decide)

set_option maxHeartbeats 8000000 in
private theorem b4x32y46 : check leaf 0 ⟨4,32,46⟩ = true :=
  from_blocks _ 67 _ (by decide) (by decide) (by decide)
   (stitch 36 31
   (stitch 12 24
   (chunk ⟨139666128224491,121042226429374,140731595128348,121281467833071⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨130988020560957,127576256573946,132653157752929,129124523076322⟩ (by decide +kernel))
   (chunk ⟨128436570900974,130492213720397,127614314321473,129826989581267⟩ (by decide +kernel))))
   (stitch 12 19
   (chunk ⟨167535511006063,165451284196600,166751963995406,164462806756136⟩ (by decide +kernel))
   (stitch 12 7
   (chunk ⟨186761529106774,188073349699848,186430864596748,187515055207882⟩ (by decide +kernel))
   (chunk ⟨101112100759727,101305174481460,99853131752476,101191041787141⟩ (by decide +kernel)))))
    (by decide)

set_option maxHeartbeats 8000000 in
private theorem b4x32y47 : check leaf 0 ⟨4,32,47⟩ = true :=
  from_blocks _ 68 _ (by decide) (by decide) (by decide)
   (stitch 36 32
   (stitch 12 24
   (chunk ⟨140557217427240,120926342293806,141345226227712,121103510870534⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨132524621858557,128985187766789,134228149771040,130837339096098⟩ (by decide +kernel))
   (chunk ⟨127410722268750,129865211023361,126913130704272,129690410369713⟩ (by decide +kernel))))
   (stitch 12 20
   (chunk ⟨164090332189718,161400991431115,163276429513169,160859792904145⟩ (by decide +kernel))
   (stitch 12 8
   (chunk ⟨187569764416687,188135936519418,186539753401466,188494492656100⟩ (by decide +kernel))
   (chunk ⟨114891802347537,115501205176441,113699290545022,115742197162990⟩ (by decide +kernel)))))
    (by decide)

private theorem b4x33y46 : check leaf 0 ⟨4,33,46⟩ = true :=
  from_blocks _ 28 _ (by decide) (by decide) (by decide)
   (stitch 12 16
   (chunk ⟨126705108392789,122291488404260,128049310094110,123315121866912⟩ (by decide +kernel))
   (stitch 12 4
   (chunk ⟨169963869140656,170181688506400,169007544694094,169394348537288⟩ (by decide +kernel))
   (chunk ⟨60322923796545,60720864398435,59758568860179,61052882402605⟩ (by decide +kernel))))
    (by decide)

private theorem b4x33y47 : check leaf 0 ⟨4,33,47⟩ = true :=
  from_blocks _ 29 _ (by decide) (by decide) (by decide)
   (stitch 12 17
   (chunk ⟨127431088007969,122765476052277,128625977670136,123842016295188⟩ (by decide +kernel))
   (stitch 12 5
   (chunk ⟨166179609513092,166000383990587,165379735491206,165379698750991⟩ (by decide +kernel))
   (chunk ⟨75202937372832,76677070935472,75270285056986,76709246695731⟩ (by decide +kernel))))
    (by decide)

private theorem b3x16y23 : check leaf 1 ⟨3,16,23⟩ = true := combine _ 0 b4x32y46 b4x32y47 b4x33y46 b4x33y47

private theorem b3x17y22 : check leaf 1 ⟨3,17,22⟩ = true :=
  from_blocks _ 26 _ (by decide) (by decide) (by decide)
   (stitch 12 14
   (chunk ⟨120916833881267,114961705867150,123909387367034,116676332866997⟩ (by decide +kernel))
   (stitch 12 2
   (chunk ⟨179967354042016,182008918177110,176269689486106,178830740827108⟩ (by decide +kernel))
   (chunk ⟨30283367532907,29705482773018,29611604319682,30890216469504⟩ (by decide +kernel))))
    (by decide)

private theorem b3x17y23 : check leaf 1 ⟨3,17,23⟩ = true :=
  from_blocks _ 27 _ (by decide) (by decide) (by decide)
   (stitch 12 15
   (chunk ⟨122918390806489,115772723014367,126482127009041,118581477683529⟩ (by decide +kernel))
   (stitch 12 3
   (chunk ⟨173482270234075,175855651128946,171563368387073,173891424932967⟩ (by decide +kernel))
   (chunk ⟨45089824836299,46107433270334,45764739944003,46983029222200⟩ (by decide +kernel))))
    (by decide)

private theorem b2x8y11 : check leaf 2 ⟨2,8,11⟩ = true := combine _ 1 b3x16y22 b3x16y23 b3x17y22 b3x17y23

private theorem b2x9y10 : check leaf 2 ⟨2,9,10⟩ = true :=
  from_blocks _ 32 _ (by decide) (by decide) (by decide)
   (stitch 12 20
   (chunk ⟨105022205681212,99466109186922,109605202498243,101282782159223⟩ (by decide +kernel))
   (stitch 12 8
   (chunk ⟨172378041166598,170630388375952,166923362428340,160822538001859⟩ (by decide +kernel))
   (chunk ⟨130215491142152,129271397006032,128065918706811,134496640348116⟩ (by decide +kernel))))
    (by decide)

private theorem b2x9y11 : check leaf 2 ⟨2,9,11⟩ = true :=
  from_blocks _ 28 _ (by decide) (by decide) (by decide)
   (stitch 12 16
   (chunk ⟨111917378118822,102404537195861,119979440927988,107850494847529⟩ (by decide +kernel))
   (stitch 12 4
   (chunk ⟨178392479630486,185072496300574,173164643754252,177752593514670⟩ (by decide +kernel))
   (chunk ⟨61765229754205,64286487314362,63664046053161,66569777405935⟩ (by decide +kernel))))
    (by decide)

private theorem b1x4y5 : check leaf 3 ⟨1,4,5⟩ = true := combine _ 2 b2x8y10 b2x8y11 b2x9y10 b2x9y11

private theorem b1x5y4 : check leaf 3 ⟨1,5,4⟩ = true := check_of_pruning (by decide) _

private theorem b2x10y10 : check leaf 2 ⟨2,10,10⟩ = true :=
  from_blocks _ 20 _ (by decide) (by decide) (by decide)
   (stitch 12 8
   (chunk ⟨118130378203030,117928936690284,117928936690284,115160366040870⟩ (by decide +kernel))
   (chunk ⟨135572265540150,136914886203021,136914886203021,138601186750120⟩ (by decide +kernel)))
    (by decide)

private theorem b2x10y11 : check leaf 2 ⟨2,10,11⟩ = true :=
  from_blocks _ 24 _ (by decide) (by decide) (by decide)
   (stitch 12 12
   (chunk ⟨106456549003387,103213829228889,112357127141908,108394761585566⟩ (by decide +kernel))
   (chunk ⟨194096645047687,199812125784432,193086204078578,195956450757520⟩ (by decide +kernel)))
    (by decide)

private theorem b2x11y10 : check leaf 2 ⟨2,11,10⟩ = true := check_of_pruning (by decide) _

private theorem b2x11y11 : check leaf 2 ⟨2,11,11⟩ = true :=
  from_blocks _ 36 _ (by decide) (by decide) (by decide)
   (stitch 12 24
   (chunk ⟨100006078212884,103280220918223,103280220918223,109201071501346⟩ (by decide +kernel))
   (stitch 12 12
   (chunk ⟨141138313667752,146889667485078,146889667485078,145958298521608⟩ (by decide +kernel))
   (chunk ⟨203494214140458,203078127150769,203078127150769,203896070746414⟩ (by decide +kernel))))
    (by decide)

private theorem b1x5y5 : check leaf 3 ⟨1,5,5⟩ = true := combine _ 2 b2x10y10 b2x10y11 b2x11y10 b2x11y11

private theorem b0x2y2 : check leaf 4 ⟨0,2,2⟩ = true := combine _ 3 b1x4y4 b1x4y5 b1x5y4 b1x5y5

theorem root_2_2 : check leaf 4 (root 2 2) = true := b0x2y2

end Wavefront.CornerRegions
