import Conjectures.NoThreeInLine.DensityGain.WholeAngular
import Conjectures.NoThreeInLine.DensityGain.JointScanBaseline
import Conjectures.NoThreeInLine.DensityGain.JointScanCancellationLimit

/-! The compensated radial scan has vanishing relative expected loss
on the full sequence of square grids of side 6k. -/
namespace Wavefront.SweepApplication
open Filter
open scoped Topology

theorem actual_retirement_vanishes :
    Tendsto (fun k : ℕ => retired k/(6*(k:ℝ))) atTop (𝓝 0) :=
  retired_tends_zero_of_risk_moments (RiskMomentAssembly.risk_moments
    (fun _ hx _ hy => CornerCover.angular_bound hx hy) RiskMomentAssembly.actual_baseline)

theorem expected_loss_vanishes : Tendsto normalizedLoss atTop (𝓝 0) :=
  loss_tends_zero actual_retirement_vanishes cancelled_times_limit

theorem density_gain : ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ∃ S : Finset (ℕ × ℕ), Legal n S ∧ (3/2+d)*(n:ℝ) ≤ S.card :=
  density_of_actual_tails actual_retirement_vanishes cancelled_times_limit

end Wavefront.SweepApplication
