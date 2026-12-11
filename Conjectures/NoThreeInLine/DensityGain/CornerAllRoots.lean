import Conjectures.NoThreeInLine.DensityGain.CornerRootAssembly
import Conjectures.NoThreeInLine.DensityGain.CornerRegion00
import Conjectures.NoThreeInLine.DensityGain.CornerRegion01
import Conjectures.NoThreeInLine.DensityGain.CornerRegion02
import Conjectures.NoThreeInLine.DensityGain.CornerRegion03
import Conjectures.NoThreeInLine.DensityGain.CornerRegion04
import Conjectures.NoThreeInLine.DensityGain.CornerRegion05
import Conjectures.NoThreeInLine.DensityGain.CornerRegion11
import Conjectures.NoThreeInLine.DensityGain.CornerRegion12
import Conjectures.NoThreeInLine.DensityGain.CornerRegion13
import Conjectures.NoThreeInLine.DensityGain.CornerRegion14
import Conjectures.NoThreeInLine.DensityGain.CornerRegion15
import Conjectures.NoThreeInLine.DensityGain.CornerRegion22
import Conjectures.NoThreeInLine.DensityGain.CornerRegion23
import Conjectures.NoThreeInLine.DensityGain.CornerRegion24
import Conjectures.NoThreeInLine.DensityGain.CornerRegion25
import Conjectures.NoThreeInLine.DensityGain.CornerRegion33
import Conjectures.NoThreeInLine.DensityGain.CornerRegion34
import Conjectures.NoThreeInLine.DensityGain.CornerRegion35
import Conjectures.NoThreeInLine.DensityGain.CornerRegion44
import Conjectures.NoThreeInLine.DensityGain.CornerRegion45
import Conjectures.NoThreeInLine.DensityGain.CornerRegion55

namespace Wavefront.CornerRegions
open BoxCover

theorem all_roots : checkRoots leaf 5 = true :=
  assemble_roots leaf
    root_0_0 root_0_1 root_0_2 root_0_3
    root_0_4 root_0_5 root_1_1 root_1_2
    root_1_3 root_1_4 root_1_5 root_2_2
    root_2_3 root_2_4 root_2_5 root_3_3
    root_3_4 root_3_5 root_4_4 root_4_5
    root_5_5

end Wavefront.CornerRegions
