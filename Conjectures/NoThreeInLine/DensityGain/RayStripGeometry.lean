import Conjectures.NoThreeInLine.DensityGain.WavefrontProgress

/-! Positive reflected rays of the field in Prellberg, arXiv:2612.12629v1,
§4–5. Parameters and lengths in this module are in unit-square coordinates. -/

open MeasureTheory Set Finset
open NoThreeInLineWavefront

namespace Wavefront.RayGeometry

def reflCoord (b : Bool) (x : ℝ) : ℝ := if b then 1-x else x
def corner (b : Bool) : ℝ := if b then 0 else 1
def slope (b : Bool) (m : ℝ) : ℝ := if b then -m else m

/-- Bounds of the preimage of an original cell after reflecting a coordinate. -/
noncomputable def lower (b : Bool) (i : Fin 6) : ℝ :=
  if b then 1-((i:ℝ)+1)/6 else (i:ℝ)/6
noncomputable def upper (b : Bool) (i : Fin 6) : ℝ :=
  if b then 1-(i:ℝ)/6 else ((i:ℝ)+1)/6

private theorem reflect_cell (b : Bool) (i : Fin 6) {z : ℝ}
    (hl : z ≠ lower b i) (hh : z ≠ upper b i) :
    ((i:ℝ)/6 ≤ reflCoord b z ∧ reflCoord b z < ((i:ℝ)+1)/6) ↔
      lower b i < z ∧ z ≤ upper b i := by
  cases b <;> simp [reflCoord, lower, upper] at * <;> grind

private theorem affine_refl (s : Bool) (y t m : ℝ) :
    reflCoord s y + t*slope s m = reflCoord s (y+t*m) := by
  cases s <;> simp [reflCoord,slope]; ring

private theorem distance_refl (r s : Bool) (x y : ℝ) :
    (1-reflCoord r x)^2+(1-reflCoord s y)^2 =
    (x-corner r)^2+(y-corner s)^2 := by
  cases r <;> cases s <;> simp [reflCoord,corner] <;> ring

noncomputable def rootRadius (r s : Bool) (x y : ℝ) : ℝ :=
  (1-reflCoord r x)^2 + (1-reflCoord s y)^2

/-- The actual swept six-by-six field along a positive ray in reflected coordinates. -/
noncomputable def rayValue (r s : Bool) (x y m t : ℝ) : ℝ :=
  Slices.field (reflCoord r (x+t)) (reflCoord s y) t (rootRadius r s x y) (slope s m)

noncomputable def beginTime (r s : Bool) (x y m : ℝ) (i j : Fin 6) : ℝ :=
  max 0 (max (Ray.entry x y (corner r) (corner s) m)
    (max (lower r i - x) ((lower s j-y)/m)))

noncomputable def endTime (r s : Bool) (x y m : ℝ) (i j : Fin 6) : ℝ :=
  min 1 (min (upper r i - x) ((upper s j-y)/m))

noncomputable def cellContribution (r s : Bool) (x y m t : ℝ) (i j : Fin 6) : ℝ :=
  (if (i:ℝ)/6 ≤ reflCoord r (x+t) ∧ reflCoord r (x+t) < ((i:ℝ)+1)/6
    then (pattern i j:ℝ)/10 else 0) *
  Slices.indicator (Slices.occupied (reflCoord r (x+t)) (reflCoord s y) t
    ((j:ℝ)/6) (((j:ℝ)+1)/6) (rootRadius r s x y)) (slope s m)

private theorem cell_ae (r s : Bool) (x y : ℝ) {m : ℝ} (hm : 0 < m) (i j : Fin 6) :
    ∀ᵐ t : ℝ, t ∈ Ioc (0:ℝ) 1 → cellContribution r s x y m t i j =
      (Ioc (beginTime r s x y m i j) (endTime r s x y m i j)).indicator
        (fun _ => (pattern i j:ℝ)/10) t := by
  filter_upwards [volume.ae_ne (lower r i-x), volume.ae_ne (upper r i-x),
    volume.ae_ne ((lower s j-y)/m), volume.ae_ne ((upper s j-y)/m),
    volume.ae_ne (Ray.entry x y (corner r) (corner s) m)] with t hxl hxu hyl hyu hent
  rintro ⟨ht, ht'⟩
  have hx := reflect_cell r i (z := x+t) (by intro h; apply hxl; linarith)
    (by intro h; apply hxu; linarith)
  have hy := reflect_cell s j (z := y+t*m)
    (by intro h; apply hyl; apply (eq_div_iff hm.ne').mpr; linarith)
    (by intro h; apply hyu; apply (eq_div_iff hm.ne').mpr; linarith)
  have hcircle : rootRadius r s x y ≤
      (1-reflCoord r (x+t))^2 + (1-(reflCoord s y + t*slope s m))^2 ↔
      Ray.entry x y (corner r) (corner s) m < t := by
    rw [rootRadius, affine_refl, distance_refl, distance_refl]
    rw [show t*m = m*t by ring, Ray.outside_iff _ _ _ _ _ _ ht]
    exact le_iff_lt_or_eq.trans (or_iff_left hent.symm)
  let X := (i:ℝ)/6 ≤ reflCoord r (x+t) ∧ reflCoord r (x+t) < ((i:ℝ)+1)/6
  let Y := slope s m ∈ Slices.occupied (reflCoord r (x+t)) (reflCoord s y) t
    ((j:ℝ)/6) (((j:ℝ)+1)/6) (rootRadius r s x y)
  have hyy : Y ↔ (lower s j < y+t*m ∧ y+t*m ≤ upper s j) ∧
      Ray.entry x y (corner r) (corner s) m < t := by
    change (_ ≤ _ ∧ _ < _ ∧ _ ≤ _) ↔ _
    rw [← and_assoc, hcircle, affine_refl, hy]
  have heq : X ∧ Y ↔ t ∈ Ioc (beginTime r s x y m i j) (endTime r s x y m i j) := by
    rw [hyy]
    change ((_ ∧ _) ∧ _) ↔ _
    rw [hx]
    simp only [Set.mem_Ioc, beginTime, endTime, max_lt_iff, le_min_iff,
      div_lt_iff₀ hm, le_div_iff₀ hm]
    constructor <;> rintro h <;> grind
  change (if X then (pattern i j : ℝ)/10 else 0) *
    Slices.indicator _ _ = _
  by_cases hX : X
  · by_cases hY : Y
    · have hI := heq.mp ⟨hX,hY⟩
      simp only [hX, ite_true, Slices.indicator, Set.indicator_of_mem hY,
        Set.indicator_of_mem hI, mul_one]
    · have hI : t ∉ Ioc (beginTime r s x y m i j) (endTime r s x y m i j) :=
        fun h => hY (heq.mpr h).2
      simp only [hX, ite_true, Slices.indicator, Set.indicator_of_notMem hY,
        Set.indicator_of_notMem hI, mul_zero]
  · have hI : t ∉ Ioc (beginTime r s x y m i j) (endTime r s x y m i j) :=
      fun h => hX (heq.mpr h).1
    simp [hX, hI]

/-- Exact positive-ray integral, with the half-open cell conventions, exit
from the root circle and both coordinate reflections accounted for. -/
theorem ray_integral_cells (r s : Bool) (x y : ℝ) {m : ℝ} (hm : 0 < m) :
    (∫ t in (0:ℝ)..1, rayValue r s x y m t) =
      ∑ i : Fin 6, ∑ j : Fin 6, max (endTime r s x y m i j - beginTime r s x y m i j) 0 *
        ((pattern i j : ℝ)/10) := by
  let I (i j : Fin 6) := Ioc (beginTime r s x y m i j) (endTime r s x y m i j)
  let g (i j : Fin 6) := (I i j).indicator (fun _ => (pattern i j:ℝ)/10)
  have hsubset (i j : Fin 6) : I i j ⊆ Ioc (0:ℝ) 1 := fun _ h =>
    ⟨lt_of_le_of_lt (le_max_left _ _) h.1, le_trans h.2 (min_le_left _ _)⟩
  have hi (i j : Fin 6) : Integrable (g i j) (volume.restrict (Ioc 0 1)) :=
    (integrable_const _).indicator measurableSet_Ioc
  have ae : ∀ᵐ t : ℝ, ∀ i j : Fin 6, t ∈ Ioc (0:ℝ) 1 →
      cellContribution r s x y m t i j = g i j t :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => cell_ae r s x y hm i j
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ i : Fin 6, ∑ j : Fin 6, g i j t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [ae] with t he
      rw [uIoc_of_le zero_le_one]
      intro ht
      change (∑ i : Fin 6, ∑ j : Fin 6, cellContribution r s x y m t i j) = _
      simp only [he _ _ ht]
    _ = _ := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ (fun j _ => hi i j)]
        apply Finset.sum_congr rfl
        intro j _
        rw [show g i j = (I i j).indicator (fun _ => (pattern i j:ℝ)/10) from rfl,
          integral_indicator_const _ measurableSet_Ioc, measureReal_restrict_apply measurableSet_Ioc,
          inter_eq_left.mpr (hsubset i j), Real.volume_real_Ioc, smul_eq_mul]
      · intro i _
        exact integrable_finsetSum _ (fun j _ => hi i j)

end Wavefront.RayGeometry
