import Conjectures.NoThreeInLine.DensityGain.WavefrontProgress

/-! Profile bounds for the six-by-six density of Prellberg, Sections 4 and 5,
arXiv 2612.12629v1. Both coordinates are in units of the grid side. -/
namespace Wavefront.ProfileCap
open NoThreeInLineWavefront Wavefront.Slices Wavefront.Angular MeasureTheory Set

def band (i : Fin 6) (x : ℝ) : Prop :=
  (i : ℝ)/6 ≤ x ∧ x < ((i : ℝ)+1)/6

noncomputable instance (i : Fin 6) (x : ℝ) : Decidable (band i x) := by unfold band; infer_instance

private theorem band_unique {i j : Fin 6} {x : ℝ} (hi : band i x) (hj : band j x) :
    i = j := by
  have h₁ : (i:ℝ) < (j:ℝ)+1 := by linarith [hi.1,hj.2]
  have h₂ : (j:ℝ) < (i:ℝ)+1 := by linarith [hj.1,hi.2]
  have h₁' : i.val < j.val+1 := by exact_mod_cast h₁
  have h₂' : j.val < i.val+1 := by exact_mod_cast h₂
  exact Fin.ext (by omega)

private theorem band_board {i : Fin 6} {x : ℝ} (hx : band i x) : 0 ≤ x ∧ x ≤ 1 := by
  have hi : (i:ℝ) ≤ 5 := by exact_mod_cast (show i.val ≤ 5 by omega)
  have hi' : (0:ℝ) ≤ i.val := by positivity
  constructor <;> linarith [hx.1,hx.2]

noncomputable def density (x y : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    if band i x ∧ band j y then (pattern i j:ℝ)/10 else 0

theorem density_eq {x y : ℝ} {a b : Fin 6} (ha : band a x) (hb : band b y) :
    density x y = (pattern a b:ℝ)/10 := by
  unfold density
  have hc (i j : Fin 6) : (band i x ∧ band j y) ↔ i = a ∧ j = b := by
    constructor
    · exact fun h => ⟨band_unique h.1 ha, band_unique h.2 hb⟩
    · rintro ⟨rfl,rfl⟩; exact ⟨ha,hb⟩
  simp_rw [hc, ite_and]
  simp

theorem density_nonneg_le (x y : ℝ) : 0 ≤ density x y ∧ density x y ≤ 31/10 := by
  by_cases hx : ∃ a : Fin 6, band a x
  · by_cases hy : ∃ b : Fin 6, band b y
    · obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      rw [density_eq ha hb]
      have h : (pattern a b : ℝ) ≤ 31 := by exact_mod_cast pattern_bound a b
      exact ⟨by positivity,by linarith⟩
    · push Not at hy
      simp [density,hy]
      norm_num
  · push Not at hx
    simp [density,hx]
    norm_num

theorem field_eq_density (X y t r u : ℝ) :
    field X y t r u = if r ≤ (1-X)^2+(1-(y+t*u))^2 then density X (y+t*u) else 0 := by
  classical
  by_cases h : r ≤ (1-X)^2+(1-(y+t*u))^2
  · rw [ite_eq_left h]
    unfold density field
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hm : u ∈ occupied X y t ((j:ℝ)/6) (((j:ℝ)+1)/6) r ↔ band j (y+t*u) := by
      simp [occupied,band,h]
    change (if band i X then (pattern i j:ℝ)/10 else 0) *
      Slices.indicator (occupied X y t ((j:ℝ)/6) (((j:ℝ)+1)/6) r) u = _
    by_cases hi : band i X <;> by_cases hj : band j (y+t*u) <;>
      simp [Slices.indicator, Set.indicator, hm, hi, hj]
  · simp [field, h, Slices.indicator, occupied, Set.indicator]

theorem field_nonneg (X y t r u : ℝ) : 0 ≤ field X y t r u := by
  rw [field_eq_density]
  split_ifs
  · exact (density_nonneg_le ..).1
  · exact le_rfl

theorem field_support {X y t r u : ℝ} (h : field X y t r u ≠ 0) :
    (0 ≤ X ∧ X ≤ 1) ∧ (0 ≤ y+t*u ∧ y+t*u ≤ 1) ∧ r ≤ (1-X)^2+(1-(y+t*u))^2 := by
  have hr : r ≤ (1-X)^2+(1-(y+t*u))^2 := by
    by_contra hn
    exact h (by simp [field_eq_density, hn])
  have hw : density X (y+t*u) ≠ 0 := by simpa [field_eq_density,hr] using h
  have hex : ∃ i j : Fin 6, band i X ∧ band j (y+t*u) := by
    by_contra! hnone
    apply hw
    unfold density
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    simp [show ¬(band i X ∧ band j (y+t*u)) from fun v => hnone i j v.1 v.2]
  obtain ⟨_,_,hi,hj⟩ := hex
  exact ⟨band_board hi,band_board hj,hr⟩

/-- Every chord meets a unit-width board. If its swept part has shorter
horizontal projection [0,w], the same bound improves by the factor w. -/
theorem profile_le_projection (x y r u w : ℝ) (hw : 0 ≤ w)
    (hs : ∀ t, field (x+t) y t r u ≠ 0 → x+t ≤ w) :
    0 ≤ profile x y r u ∧ profile x y r u ≤ 31/10*w := by
  let g (t : ℝ) := field (x+t) y t r u
  let s := Icc (-x) (w-x)
  have hind : IntervalIntegrable (s.indicator (fun _ => (31/10:ℝ))) volume (-1) 1 :=
    (intervalIntegrable_iff).mpr ((intervalIntegrable_const (μ := volume) (a := -1) (b := 1)
      (c := (31/10:ℝ))).def'.indicator measurableSet_Icc)
  have hp (t : ℝ) : g t ≤ s.indicator (fun _ => (31/10:ℝ)) t := by
    by_cases h : g t = 0
    · rw [h]; exact Set.indicator_nonneg (fun _ _ => by norm_num) _
    have h₁ := (field_support h).1.1
    have h₂ := hs t h
    have hmem : t ∈ s := ⟨by linarith, by linarith⟩
    rw [Set.indicator_of_mem hmem]
    dsimp [g]
    rw [field_eq_density]
    split_ifs
    · exact (density_nonneg_le ..).2
    · norm_num
  change 0 ≤ (∫ t in (-1:ℝ)..1, g t) ∧ (∫ t in (-1:ℝ)..1, g t) ≤ _
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => field_nonneg ..), ?_⟩
  calc
    _ ≤ ∫ t in (-1:ℝ)..1, s.indicator (fun _ => (31/10:ℝ)) t :=
      intervalIntegral.integral_mono_on (by norm_num) (field_interval_integrable ..) hind (fun t _ => hp t)
    _ ≤ ∫ t : ℝ, s.indicator (fun _ => (31/10:ℝ)) t := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_le_integral
        ((integrableOn_const (μ := volume) (s := s) (C := (31/10:ℝ))
          (by simp [s, Real.volume_Icc])).integrable_indicator measurableSet_Icc) <|
        Filter.Eventually.of_forall (fun t => Set.indicator_nonneg (fun _ _ => by norm_num) t)
    _ = _ := by
      rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le (by linarith : -x ≤ w-x)]
      simp only [smul_eq_mul]
      ring

theorem chord_cap (x y r u : ℝ) : 0 ≤ profile x y r u ∧ profile x y r u ≤ 31/10 := by
  simpa using profile_le_projection x y r u 1 (by norm_num) (fun _ h => (field_support h).1.2)

def radiusSq (x y : ℝ) := (1-x)^2+(1-y)^2

/-- In the transposed chart the matrix of cell weights is the same. -/
theorem density_swap (x y : ℝ) : density x y = density y x := by
  unfold density
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : band i y <;> by_cases hj : band j x <;> simp [hi,hj,pattern_symmetric j i]

noncomputable def axisProfile (x y : ℝ) (axis : Fin 2) (u : ℝ) : ℝ :=
  if axis = 0 then profile x y (radiusSq x y) u else profile y x (radiusSq x y) u

noncomputable def energy (x y : ℝ) : ℝ := angularEnergy (axisProfile x y)

theorem energy_swap (x y : ℝ) : energy x y = energy y x := by
  unfold energy angularEnergy axisProfile
  simp only [ite_true, ite_false, Fin.isValue, one_ne_zero]
  have hr : radiusSq x y = radiusSq y x := add_comm _ _
  rw [hr]
  simp_rw [add_comm ((profile x y (radiusSq y x) _)^2)]

theorem axis_integrable (x y : ℝ) (axis : Fin 2) :
    IntervalIntegrable (fun u => (axisProfile x y axis u)^2) volume (-1) 1 := by
  unfold axisProfile
  split_ifs <;> exact (squared_profile_bv _ _ _ _).intervalIntegrable (μ := volume) (Set.Subset.rfl)

/-- For roots sufficiently far from the northeast corner, the already-swept
part of every chord lies in a board strip of horizontal width at most 2/7. -/
theorem early_profile {x y r : ℝ} (hr : 74/49 ≤ r) (u : ℝ) :
    0 ≤ profile x y r u ∧ profile x y r u ≤ 31/35 := by
  have h := profile_le_projection x y r u (2/7) (by norm_num) (by
    intro t ht
    obtain ⟨⟨_,hX⟩,⟨hy,hY⟩,hc⟩ := field_support ht
    have hysq : (1-(y+t*u))^2 ≤ 1 := by
      nlinarith [mul_nonneg hy (show 0 ≤ 2-(y+t*u) by linarith)]
    by_contra! hgt
    have hp := mul_pos (show 0 < 5/7 - (1-(x+t)) by linarith)
      (show 0 < 5/7 + (1-(x+t)) by linarith)
    nlinarith)
  convert h using 2
  norm_num

theorem early_energy {x y : ℝ} (hr : 74/49 ≤ radiusSq x y) : energy x y ≤ 3844/1225 := by
  have hb (axis : Fin 2) (u : ℝ) :
      0 ≤ axisProfile x y axis u ∧ axisProfile x y axis u ≤ 31/35 := by
    unfold axisProfile
    split_ifs <;> exact early_profile hr u
  unfold energy angularEnergy
  calc
    _ ≤ ∫ _u in (-1:ℝ)..1, 2*(31/35:ℝ)^2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((axis_integrable x y 0).add (axis_integrable x y 1)) intervalIntegrable_const
      intro u _
      have h₀ := pow_le_pow_left₀ (hb 0 u).1 (hb 0 u).2 2
      have h₁ := pow_le_pow_left₀ (hb 1 u).1 (hb 1 u).2 2
      linarith
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

theorem southwest_eighth {x y : ℝ} (hx : x ≤ 1/8) (hy : y ≤ 1/8) :
    energy x y < 82/25 := by
  apply lt_of_le_of_lt (early_energy ?_) (by norm_num)
  unfold radiusSq
  nlinarith [sq_nonneg (x-1/8),sq_nonneg (y-1/8)]

end Wavefront.ProfileCap
