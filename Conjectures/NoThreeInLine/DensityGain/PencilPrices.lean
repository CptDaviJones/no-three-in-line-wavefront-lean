import Conjectures.NoThreeInLine.DensityGain.PencilLabels
import Conjectures.NoThreeInLine.DensityGain.JointScanWitnessGroups

/-! Within one witness group the two optional marked sites differ from
the trial site and from each other. Each optional sum therefore has the
same set of previous labels throughout its expansion. -/
namespace Wavefront.JointScan.Mixed.Groups
open Finset
open Paper.Pencils
open scoped Classical

noncomputable def markPrice (m : Point → ℝ) (old : Finset Point) : Option Point → ℝ
  | none => 1
  | some j => if j ∈ old then 1 else m j

private theorem sites_of_some {n H : ℕ} {u w i j : Point} (h : some j ∈ choices n H u w i) :
    j ∈ witnessSites n u w i := by
  by_cases hh : Paper.lineHeight u i ≤ H
  · simp [choices,hh] at h
  · simpa [choices,hh] using h

theorem expand_extension {n H : ℕ} {u w : Point} (m : Point → ℝ) (β : ℝ)
    (old : Finset Point) :
    ∑ g ∈ atoms n H u w, extension (cap β) m old (labels g) =
      ∑ i ∈ Mixed.offLine n u w, (if i ∈ old then β else m i) *
        ((∑ j ∈ choices n H u w i, markPrice m old j) *
          (∑ j ∈ choices n H w u i, markPrice m old j)) := by
  classical
  rw [atoms,sum_sigma]
  apply sum_congr rfl
  intro i hi
  have hnc : ¬ Paper.col u w i := (mem_filter.mp hi).2
  rw [sum_product,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro q hq
  cases j with
  | none =>
    cases q with
    | none => simp [labels,mark,extension,cap,markPrice]
    | some q =>
      have hqi := (mem_filter.mp (sites_of_some hq)).2.2.2.1
      simp [labels,mark,extension,cap,markPrice,hqi]
  | some j =>
    obtain ⟨_,_,_,hji,huj⟩ := mem_filter.mp (sites_of_some hj)
    cases q with
    | none => simp [labels,mark,extension,cap,markPrice,hji]
    | some q =>
      obtain ⟨_,_,_,hqi,hwq⟩ := mem_filter.mp (sites_of_some hq)
      have hqj : q ≠ j := by
        rintro rfl
        exact hnc (Paper.col_of_same hqi.symm (Paper.col_cycle huj) (Paper.col_cycle hwq)
          (by simp [Paper.col]))
      simp [labels,mark,extension,cap,markPrice,hji,hqi,hqj]

private theorem markPrice_nonneg (m : Point → ℝ) (hm : ∀ i, 0 ≤ m i) (old : Finset Point)
    (j : Option Point) : 0 ≤ markPrice m old j := by
  cases j <;> simp only [markPrice]
  · norm_num
  · split <;> first | exact zero_le_one | exact hm _

theorem choice_cost (k : ℕ) (hk : 0 < k) (u w i : Point) (hu : u ∈ board (6*k))
    (hi : i ∈ board (6*k)) (hui : u ≠ i) (old : Finset Point) :
    ∑ j ∈ choices (6*k) 3 u w i, markPrice (SweepApplication.weight k) old j ≤
      (old.card+7:ℝ) * charge (oldDirs u old) u i := by
  classical
  let m := SweepApplication.weight k
  let E := oldDirs u old
  let W := witnessSites (6*k) u w i
  have h₀ := (charge_bounds E u i).1
  have hmass := (SweepApplication.line_mass_height k hk u i hu hi hui)
  have markLine : (∑ j ∈ W, m j) ≤ Paper.lineMass (6*k) m u i := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨hb,_,_,_,hc⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hb,hc⟩
    · exact fun j _ _ => SweepApplication.weight_nonneg k j
  have hline : (∑ j ∈ W, m j) ≤ (31/5)*charge E u i := by
    apply markLine.trans (hmass.trans _)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (invHeight_le_charge _ _ _) (by norm_num)
  by_cases hh : Paper.lineHeight u i ≤ 3
  · simp only [choices,ite_eq_left hh,sum_singleton,markPrice]
    have hpos : (0:ℝ) < Paper.lineHeight u i := by exact_mod_cast Paper.height_positive hui
    have hhi : (Paper.lineHeight u i:ℝ) ≤ 3 := by exact_mod_cast hh
    have hsmall : 1 ≤ 3*invHeight u i := by
      rw [invHeight,←div_eq_mul_inv]
      exact (le_div_iff₀ hpos).2 (by linarith)
    exact hsmall.trans (mul_le_mul (by have := (Nat.cast_nonneg old.card : 0 ≤ (old.card:ℝ)); linarith : (3:ℝ) ≤ old.card+7)
      (invHeight_le_charge _ _ _) (by unfold invHeight; positivity) (by positivity))
  · simp only [choices,ite_eq_right hh]
    rw [sum_image (by intro a _ b _ he; exact Option.some.inj he)]
    change (∑ j ∈ W, if j ∈ old then (1:ℝ) else m j) ≤ _
    by_cases hold : oldJoin u i old
    · have hcharge : charge E u i = 1 := hit_charge hui hold
      rw [hcharge,mul_one] at hline ⊢
      have hpoint (j : Point) : (if j ∈ old then (1:ℝ) else m j) ≤ (if j ∈ old then 1 else 0)+m j := by
        split_ifs <;> linarith [SweepApplication.weight_nonneg k j]
      apply (sum_le_sum (fun j _ => hpoint j)).trans
      rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
      have hc : (W.filter (· ∈ old)).card ≤ old.card :=
        card_le_card (fun j hj => (mem_filter.mp hj).2)
      have hc' : ((W.filter (· ∈ old)).card:ℝ) ≤ old.card := by exact_mod_cast hc
      linarith
    · have no (j : Point) (hj : j ∈ W) : j ∉ old := by
        obtain ⟨_,hju,_,_,hc⟩ := mem_filter.mp hj
        exact fun ho => hold ⟨j,ho,hju.symm,hc⟩
      have hplain : (∑ j ∈ W, if j ∈ old then (1:ℝ) else m j) = ∑ j ∈ W, m j :=
        sum_congr rfl (fun j hj => ite_eq_right (no j hj))
      rw [hplain]
      exact hline.trans (mul_le_mul_of_nonneg_right (by have := (Nat.cast_nonneg old.card : 0 ≤ (old.card:ℝ)); linarith) h₀)

theorem extension_cost {k : ℕ} (hk : 0 < k) (u w : Point) (hu : u ∈ board (6*k))
    (hw : w ∈ board (6*k)) (β : ℝ) (hβ : 0 ≤ β) (old : Finset Point) :
    ∑ g ∈ atoms (6*k) 3 u w, extension (cap β) (SweepApplication.weight k) old (labels g) ≤
      (old.card+7:ℝ)^2 * (β*old.card + ((31/10)/(6*(k:ℝ)))*
        ∑ i ∈ Paper.Pencils.offLine (6*k) u w,
          charge (oldDirs u old) u i * charge (oldDirs w old) w i) := by
  classical
  let M := SweepApplication.weight k
  let S := Mixed.offLine (6*k) u w
  let z (p i : Point) := charge (oldDirs p old) p i
  let c : ℝ := old.card+7
  let bound : ℝ := (31/10)/(6*(k:ℝ))
  have hm := SweepApplication.weight_nonneg k
  have gc : 0 ≤ c := by dsimp [c]; positivity
  have gb : 0 ≤ bound := by dsimp [bound]; positivity
  rw [expand_extension]
  have point (i : Point) (hi : i ∈ S) :
      (if i ∈ old then β else M i) *
        ((∑ j ∈ choices (6*k) 3 u w i, markPrice M old j) *
          (∑ j ∈ choices (6*k) 3 w u i, markPrice M old j)) ≤
      c^2*((if i ∈ old then β else 0) + bound*(z u i*z w i)) := by
    obtain ⟨hib,hc⟩ := mem_filter.mp hi
    have hui : u ≠ i := by rintro rfl; exact hc (by simp [Paper.col])
    have hwi : w ≠ i := by rintro rfl; exact hc (by simp [Paper.col,mul_comm])
    have h₁ := choice_cost k hk u w i hu hib hui old
    have h₂ := choice_cost k hk w u i hw hib hwi old
    have hpair := mul_le_mul h₁ h₂ (sum_nonneg (fun j _ => markPrice_nonneg M hm old j))
      (mul_nonneg gc (charge_bounds _ _ _).1)
    change _ ≤ (c*z u i)*(c*z w i) at hpair
    by_cases ho : i ∈ old
    · simp only [ite_eq_left ho]
      have zu := charge_bounds (oldDirs u old) u i
      have zw := charge_bounds (oldDirs w old) w i
      change 0 ≤ z u i ∧ z u i ≤ 1 at zu
      change 0 ≤ z w i ∧ z w i ≤ 1 at zw
      apply (mul_le_mul_of_nonneg_left hpair hβ).trans
      have prod := mul_le_mul zu.2 zw.2 zw.1 (zero_le_one' ℝ)
      have hcap : z u i*z w i ≤ 1 := by simpa using prod
      have hn := mul_nonneg gb (mul_nonneg zu.1 zw.1)
      nlinarith [mul_le_mul_of_nonneg_left hcap (mul_nonneg hβ (sq_nonneg c)),
        mul_nonneg (sq_nonneg c) hn]
    · simp only [ite_eq_right ho,zero_add]
      apply (mul_le_mul_of_nonneg_left hpair (hm i)).trans
      have hcap := SweepApplication.sharp_weight_cap k i
      change M i ≤ bound at hcap
      have hzu : 0 ≤ z u i := (charge_bounds (oldDirs u old) u i).1
      have hzw : 0 ≤ z w i := (charge_bounds (oldDirs w old) w i).1
      nlinarith [mul_le_mul_of_nonneg_right hcap (mul_nonneg (sq_nonneg c) (mul_nonneg hzu hzw))]
  apply (sum_le_sum point).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,←sum_filter,sum_const,nsmul_eq_mul]
  change c^2*(_+bound*_) ≤ c^2*(_+bound*_)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
  have hS : S = Paper.Pencils.offLine (6*k) u w := by ext i; simp [S,Mixed.offLine,Paper.Pencils.offLine]
  rw [←hS]
  apply add_le_add _ (le_refl _)
  have hc : (S.filter (· ∈ old)).card ≤ old.card := card_le_card (fun i hi => (mem_filter.mp hi).2)
  simpa only [mul_comm β] using mul_le_mul_of_nonneg_right (by exact_mod_cast hc :
    ((S.filter (· ∈ old)).card:ℝ) ≤ old.card) hβ

end Wavefront.JointScan.Mixed.Groups
