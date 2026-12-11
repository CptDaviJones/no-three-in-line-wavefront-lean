import Conjectures.NoThreeInLine.DensityGain.JointScanActualWord
import Conjectures.NoThreeInLine.DensityGain.RiskMomentAssembly
import Conjectures.NoThreeInLine.DensityGain.PairWordGeometry

namespace Wavefront.RiskMomentAssembly

open JointScan JointScan.Paper JointScan.Mixed.Groups SweepApplication PairWords SplitMomentSum Finset Filter
open scoped Classical Topology

/-- Every admissible word of r ordered pairs has a bounded mixed moment;
for words whose joins all have large height the constant tends to one.
This discharges the complete probabilistic input to the retirement moment. -/
theorem actual_baseline : Baseline := by
  intro r _ η hη
  obtain ⟨D,_,C,hC,hb⟩ := rooted_word_bounds (2*r) hη
  refine ⟨D,C,hC.le,?_⟩
  filter_upwards [hb] with k hb
  intro v hv l hl hlen
  have hpair (q) (hq : q ∈ l) : AdmissiblePair (6*k) v q := admissible_prior v (hl q hq)
  have hseen : seen l ⊆ (board (6*k)).erase v := seen_subset l (fun q h =>
    ⟨mem_erase.mpr ⟨(hpair q h).root_left.symm,(hpair q h).board_left⟩,
     mem_erase.mpr ⟨(hpair q h).root_right.symm,(hpair q h).board_right⟩⟩)
  have hsite (t : Tag) (ht : t ∈ tags l) : t.site ∈ board (6*k) := by
    apply (erase_subset _ _).trans' hseen
    rw [←tag_sites]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem ht)
  have hnot : v ∉ ids (tags l) := by
    intro h
    have hs : v ∈ seen l := by rw [←tag_sites];exact List.mem_toFinset.mpr h
    exact notMem_erase v _ (hseen hs)
  have he := hb v hv (tags l) hsite hnot (by rw [tags_length,hlen])
  have hprice : extension (fun _ => 1) (weight k) ∅ (tags l) = price (fee k) l := by
    rw [newTags_product,sdiff_empty,tag_sites,mass_word k l (fun q h => (hpair q h).distinct)]
  have hpay : (fun o => saved k v o*payoff (randomTerm k) l o) = rootedPay (policy k) v (tags l) := by
    funext o
    rw [payoff_tags];rfl
  rw [hpay]
  rw [hprice] at he
  by_cases hd : dirty (flag v D) l
  · rw [ite_eq_left hd,mul_comm (price (fee k) l) C]
    exact he.1
  · rw [ite_eq_right hd,mul_comm (price (fee k) l) (1+η)]
    apply he.2
    change ∀ a ∈ insert v (ids (tags l)).toFinset, ∀ b ∈ insert v (ids (tags l)).toFinset, a ≠ b → _
    rw [tag_sites]
    exact clean_heights v D l (fun q h => ⟨(hpair q h).root_left,(hpair q h).distinct,(hpair q h).line⟩) hd

/-- The angular certificate alone now supplies the full retirement tail. -/
theorem retirement_from_angular (certificate : ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ y ∈ Set.Icc (0:ℝ) 1, ProfileCap.energy x y ≤ 33/10) :
    Tendsto (fun k : ℕ => retired k/(6*(k:ℝ))) atTop (𝓝 0) :=
  retired_tends_zero_of_risk_moments (risk_moments certificate actual_baseline)

end Wavefront.RiskMomentAssembly
