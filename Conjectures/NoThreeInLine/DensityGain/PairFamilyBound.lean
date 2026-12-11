import Conjectures.NoThreeInLine.DensityGain.JointScanGeometry

/-! An upper bound for the actual ordered sum over collinear pairs.
Directions may overlap on sector boundaries. -/
namespace Wavefront.PairFamilyBound
open JointScan JointScan.Paper Finset

noncomputable def indicator (s : Finset Point) (m : Point → ℝ) (z : Point) : ℝ :=
  if z ∈ s then m z else 0

noncomputable def partners (p z : Point) (m : Point → ℝ) (t : List Point) : ℝ := by
  classical
  exact (t.map fun w => if col p z w then m w else 0).sum

noncomputable def pairMass (p : Point) (m : Point → ℝ) : List Point → ℝ
  | [] => 0
  | z :: t => m z * partners p z m t + pairMass p m t

private theorem new_pairs {ι : Type*} (D : Finset ι) (family : ι → Finset Point)
    (p z : Point) (m : Point → ℝ) (hm : ∀ w, 0 ≤ m w) (t : List Point)
    (hc : ∀ w ∈ t, col p z w → ∃ j ∈ D, z ∈ family j ∧ w ∈ family j) :
    m z * partners p z m t ≤ ∑ j ∈ D, indicator (family j) m z *
      (t.map (indicator (family j) m)).sum := by
  classical
  induction t with
  | nil => simp [partners]
  | cons w t ih =>
    have ht := ih (fun q hq => hc q (by simp [hq]))
    have hw : m z * (if col p z w then m w else 0) ≤
        ∑ j ∈ D, indicator (family j) m z * indicator (family j) m w := by
      have hn (j : ι) (a : Point) : 0 ≤ indicator (family j) m a := by
        unfold indicator; split_ifs <;> first | exact hm a | exact le_rfl
      by_cases h : col p z w
      · obtain ⟨j,hj,hz,hw⟩ := hc w (by simp) h
        rw [ite_eq_left h]
        simpa [indicator,hz,hw] using
          (single_le_sum (f := fun i => indicator (family i) m z * indicator (family i) m w)
            (fun i _ => mul_nonneg (hn i z) (hn i w)) hj)
      · simp only [ite_eq_right h,mul_zero]
        exact sum_nonneg (fun i _ => mul_nonneg (hn i z) (hn i w))
    simp only [partners,List.map_cons,List.sum_cons,mul_add,sum_add_distrib] at ht ⊢
    exact add_le_add hw ht

private theorem list_bound {ι : Type*} (D : Finset ι) (family : ι → Finset Point)
    (p : Point) (m : Point → ℝ) (hm : ∀ w, 0 ≤ m w) (t : List Point) (hn : t.Nodup)
    (hc : ∀ z ∈ t, ∀ w ∈ t, z ≠ w → col p z w → ∃ j ∈ D, z ∈ family j ∧ w ∈ family j) :
    2*pairMass p m t ≤ ∑ j ∈ D, ((t.map (indicator (family j) m)).sum)^2 := by
  classical
  induction t with
  | nil => simp [pairMass]
  | cons z t ih =>
    have ht := ih hn.of_cons (fun a ha b hb => hc a (by simp [ha]) b (by simp [hb]))
    have hp := new_pairs D family p z m hm t (fun w hw => hc z (by simp) w (by simp [hw])
      (fun he => (List.nodup_cons.mp hn).1 (he ▸ hw)))
    have hsplit (j : ι) :
        (((z::t).map (indicator (family j) m)).sum)^2 =
          2*(indicator (family j) m z*(t.map (indicator (family j) m)).sum) +
            ((t.map (indicator (family j) m)).sum)^2 + (indicator (family j) m z)^2 := by
      simp only [List.map_cons,List.sum_cons]; ring
    simp_rw [hsplit,sum_add_distrib,← mul_sum]
    rw [pairMass]
    linarith [sum_nonneg (s := D) (fun j _ => sq_nonneg (indicator (family j) m z))]

theorem pair_mass_le {ι : Type*} (D : Finset ι) (family : ι → Finset Point)
    (p : Point) (m : Point → ℝ) (hm : ∀ w, 0 ≤ m w) (t : List Point) (hn : t.Nodup)
    (hc : ∀ z ∈ t, ∀ w ∈ t, z ≠ w → col p z w → ∃ j ∈ D, z ∈ family j ∧ w ∈ family j) :
    pairMass p m t ≤ (∑ j ∈ D, (∑ z ∈ family j, m z)^2)/2 := by
  classical
  have hl := list_bound D family p m hm t hn hc
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2
  rw [mul_comm]
  apply hl.trans (sum_le_sum (fun j _ => ?_))
  have hnon : 0 ≤ (t.map (indicator (family j) m)).sum := by
    apply List.sum_nonneg
    intro a ha
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp ha
    unfold indicator; split_ifs <;> first | exact hm w | exact le_rfl
  apply pow_le_pow_left₀ hnon _ 2
  rw [← List.sum_toFinset _ hn]
  change (∑ z ∈ t.toFinset, if z ∈ family j then m z else 0) ≤ _
  rw [←sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.mp hz).2) (fun z _ _ => hm z)

end Wavefront.PairFamilyBound
