import Conjectures.NoThreeInLine.DensityGain.GridDirectionCover
import Conjectures.NoThreeInLine.DensityGain.PairFamilyBound
import Conjectures.NoThreeInLine.DensityGain.JointScanLineMass

/-! Uniform comparison of the ordered earlier-pair mass on the radial
board with the continuum angular integral. -/
namespace Wavefront.ActualPairRisk
open JointScan JointScan.Paper GridDirectionCover GridDirectionalRisk GridProfile
  SweepApplication ProfileCap PairFamilyBound Finset Filter
open scoped Topology

theorem weight_orient (k : ℕ) (s : Bool) (z : Point) :
    weight k (orient s z) = weight k z := by
  cases s
  · rfl
  · by_cases h : z ∈ board (6*k)
    · have h' : z.1 < 6*k ∧ z.2 < 6*k := by simpa [board] using h
      simp [weight,orient,h'.1,h'.2,NoThreeInLineWavefront.siteMass,
        NoThreeInLineWavefront.pattern_symmetric (NoThreeInLineWavefront.cell ⟨z.2,h'.2⟩)
          (NoThreeInLineWavefront.cell ⟨z.1,h'.1⟩)]
    · have h' : ¬(z.1 < 6*k ∧ z.2 < 6*k) := by simpa [board] using h
      simp [orient,weight,h',and_comm]

private theorem flat_bound {k : ℕ} (hk : 0 < k) (p : Point) :
    (∑ z ∈ flat k p none, weight k z)^2 ≤ 4 := by
  classical
  let w : Point := (p.1+1,p.2)
  have hline : flat k p none = (board (6*k)).filter (col p w) := by
    ext z
    simp [flat,w,col,sub_eq_zero]
  have hh : p ≠ w := fun he => by have h := congrArg Prod.fst he; dsimp [w] at h; omega
  have h := all_line_mass k hk p w hh
  change (∑ z ∈ (board (6*k)).filter (col p w), weight k z) < _ at h
  rw [← hline] at h
  have hnon := sum_nonneg (s := flat k p none) (fun z _ => weight_nonneg k z)
  nlinarith [mul_self_le_mul_self hnon (show (∑ z ∈ flat k p none, weight k z) ≤ 2 by linarith)]

private theorem family_sum (k : ℕ) (p : Point) (s : Bool) (j : Dir) :
    (∑ z ∈ family k p (s,j), weight k z) = ∑ z ∈ flat k (orient s p) j, weight k z := by
  unfold family
  rw [sum_image (by intro a _ b _ he; simpa using congrArg (orient s) he)]
  exact sum_congr rfl fun a _ => weight_orient k s a

private theorem orientation_sum {k : ℕ} (hk : 0 < k) (p : Point) (s : Bool) :
    (∑ j ∈ indices (6*k), (∑ z ∈ family k p (s,j), weight k z)^2) ≤ 4+squares k (orient s p) := by
  classical
  simp_rw [family_sum]
  rw [indices,sum_insert (by simp),sum_image (fun _ _ _ _ => Option.some.inj),sum_sigma]
  exact add_le_add_left (flat_bound hk _) _

noncomputable def offset : ℝ :=
  (8 + 2*GridDirectionalRisk.error+scale^2*(2*(2*UniformDirections.C+UniformDirections.K)))/2

theorem earlier_pairs_le {k : ℕ} (hk : 0 < k) {p : Point} (hp : p ∈ board (6*k))
    (l : List Point) (hn : l.Nodup) (he : ∀ z ∈ l, Early (6*k) p z) :
    pairMass p (weight k) l ≤
      (3*scale^2/Real.pi^2)*energy (mid (6*k) p.1) (mid (6*k) p.2)*
        Real.log (6*(k:ℝ)) + offset := by
  have h := pair_mass_le (univ ×ˢ indices (6*k)) (family k p) p (weight k) (weight_nonneg k) l hn
    (fun z hz w hw _ hc => covers hp (he z hz) (he w hw) hc)
  rw [sum_product,Fintype.sum_bool] at h
  have h₀ := orientation_sum hk p false
  have h₁ := orientation_sum hk p true
  have ha := squares_two_axes hk hp
  change _ ≤ 4+squares k p at h₀
  change _ ≤ 4+squares k p.swap at h₁
  calc
    _ ≤ _ := h
    _ ≤ ((4+squares k p.swap)+(4+squares k p))/2 :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₀) (by norm_num)
    _ = (8+(squares k p+squares k p.swap))/2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (add_le_add_right ha 8) (by norm_num)
    _ = _ := by unfold offset; ring

theorem radial_prefix {n : ℕ} {p : Point} {l tail : List Point}
    (hl : radialOrder n = l ++ p::tail) :
    l.Nodup ∧ ∀ z ∈ l, Early n p z := by
  have hn := radialOrder_nodup n
  have ho := radialOrder_sorted n
  rw [hl,List.nodup_append] at hn
  rw [hl,List.pairwise_append] at ho
  refine ⟨hn.1,fun z hz => ⟨?_,?_,ho.2.2 z hz p (by simp)⟩⟩
  · exact hn.2.2 z hz p (by simp)
  · have hh : z ∈ radialOrder n := by rw [hl]; simp [hz]
    simpa [board] using (mem_radialOrder n z).1 hh

private theorem mid_mem {n i : ℕ} (hi : i < n) : mid n i ∈ Set.Icc 0 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
  exact ⟨by unfold mid; positivity,(div_le_iff₀ hn).2 (by linarith)⟩

theorem eventually_risk
    (certificate : ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, energy x y ≤ 33/10) :
    ∀ᶠ k : ℕ in atTop, ∀ (p : Point) (l tail : List Point), radialOrder (6*k) = l++p::tail →
      pairMass p (weight k) l ≤ (1-2*margin)*Real.log (6*(k:ℝ)) := by
  let slack := (1-2*margin) - 3*scale^2*(33/10)/Real.pi^2
  have hslack : 0 < slack := sub_pos.mpr angular_margin
  have hside := tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<6)
  have hlog := Real.tendsto_log_atTop.comp hside
  filter_upwards [eventually_gt_atTop 0,(tendsto_atTop.1 hlog (max 0 (offset/slack)))] with k hk hlog'
  intro p l tail hl
  have hmem : p ∈ radialOrder (6*k) := by rw [hl]; simp
  have hp := (mem_radialOrder (6*k) p).1 hmem
  obtain ⟨hn,he⟩ := radial_prefix hl
  have h := earlier_pairs_le hk (by simpa [board] using hp) l hn he
  change max 0 (offset/slack) ≤ Real.log (6*(k:ℝ)) at hlog'
  have ho := (div_le_iff₀ hslack).1 ((le_max_right ..).trans hlog')
  have ha := certificate _ (mid_mem hp.1) _ (mid_mem hp.2)
  have hc : 0 ≤ (3*scale^2/Real.pi^2)*Real.log (6*(k:ℝ)) :=
    mul_nonneg (by positivity) ((le_max_left ..).trans hlog')
  have hb := mul_le_mul_of_nonneg_right ha hc
  dsimp only [slack] at ho
  calc
    _ ≤ _ := h
    _ = _ := by rw [mul_right_comm (3*scale^2/Real.pi^2),mul_comm _ (energy ..)]
    _ ≤ _ := add_le_add hb ho
    _ = _ := by ring

end Wavefront.ActualPairRisk
