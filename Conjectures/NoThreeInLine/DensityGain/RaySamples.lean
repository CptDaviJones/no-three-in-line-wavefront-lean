import Conjectures.NoThreeInLine.DensityGain.RayStripGeometry

/-! A uniform one-sided lattice sampling error for an actual reflected
wavefront ray. Closed endpoints allow lattice points on any matrix edge
or on the threshold circle. -/
open Finset MeasureTheory
namespace Wavefront.RaySamples
open RayGeometry NoThreeInLineWavefront

theorem lattice_count (S : Finset ℤ) (t h A B : ℝ) (hh : 0 < h)
    (hs : ∀ j ∈ S, A ≤ t+j*h ∧ t+j*h ≤ B) :
    (S.card:ℝ) ≤ max (B-A) 0/h+1 := by
  by_cases hn : S.Nonempty
  · let l := S.min' hn
    let b := S.max' hn
    have hL := hs l (S.min'_mem hn)
    have hB := hs b (S.max'_mem hn)
    have hsub : S ⊆ Icc l b := fun z hz => mem_Icc.mpr ⟨S.min'_le z hz,S.le_max' z hz⟩
    have hlb : l ≤ b := S.min'_le b (S.max'_mem hn)
    have hc : (S.card:ℤ) ≤ b+1-l := by
      rw [← Int.card_Icc_of_le l b (by omega)]
      exact_mod_cast card_le_card hsub
    have hc' : (S.card:ℝ) ≤ b+1-(l:ℝ) := by exact_mod_cast hc
    have hlen : (b:ℝ)-l ≤ max (B-A) 0/h := by
      apply (le_div_iff₀ hh).mpr
      apply le_trans _ (le_max_left _ _)
      linarith
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity

private theorem reflected_band {r : Bool} (i : Fin 6) {z : ℝ}
    (h : (i:ℝ)/6 ≤ reflCoord r z ∧ reflCoord r z < ((i:ℝ)+1)/6) :
    lower r i ≤ z ∧ z ≤ upper r i := by
  cases r <;> simp only [reflCoord,lower,upper,ite_true,ite_false,Bool.false_eq_true] at * <;>
    constructor <;> linarith [h.1,h.2]

private theorem cell_point (r s : Bool) (x y m t : ℝ) (i j : Fin 6) (hm : 0 < m)
    (ht : 0 < t) (ht' : t ≤ 1) :
    cellContribution r s x y m t i j ≤
      if beginTime r s x y m i j ≤ t ∧ t ≤ endTime r s x y m i j
      then (pattern i j:ℝ)/10 else 0 := by
  classical
  let e := RayGeometry.slope s m
  let good := Slices.occupied (reflCoord r (x+t)) (reflCoord s y) t
    ((j:ℝ)/6) (((j:ℝ)+1)/6) (rootRadius r s x y)
  by_cases hx : (i:ℝ)/6 ≤ reflCoord r (x+t) ∧ reflCoord r (x+t) < ((i:ℝ)+1)/6
  · by_cases hy : e ∈ good
    · obtain ⟨hxl,hxu⟩ := reflected_band i hx
      have ey : reflCoord s y + t * e = reflCoord s (y+t*m) := by
        cases s <;> simp [e,RayGeometry.slope,reflCoord]; ring
      change (j:ℝ)/6 ≤ reflCoord s y + t*e ∧ reflCoord s y+t*e < ((j:ℝ)+1)/6 ∧
        rootRadius r s x y ≤ (1-reflCoord r (x+t))^2 + (1-(reflCoord s y+t*e))^2 at hy
      rw [ey] at hy
      obtain ⟨hyl,hyu⟩ := reflected_band j ⟨hy.1,hy.2.1⟩
      have hrad (X Y : ℝ) : (1-reflCoord r X)^2+(1-reflCoord s Y)^2 =
          (X-RayGeometry.corner r)^2+(Y-RayGeometry.corner s)^2 := by
        cases r <;> cases s <;> simp [reflCoord,RayGeometry.corner] <;> ring
      have hc := hy.2.2
      unfold rootRadius at hc
      rw [hrad,hrad, mul_comm t m] at hc
      have hent := (Ray.outside_iff x y (RayGeometry.corner r) (RayGeometry.corner s) m t ht).1 hc
      have htimes : beginTime r s x y m i j ≤ t ∧ t ≤ endTime r s x y m i j := by
        simp only [beginTime,endTime,max_le_iff,le_min_iff,div_le_iff₀ hm,le_div_iff₀ hm]
        exact ⟨⟨ht.le,hent,by linarith,by linarith⟩,ht',by linarith,by linarith⟩
      have hg : e ∈ good := by
        change _ ≤ _ ∧ _ < _ ∧ _ ≤ _
        rw [ey]
        exact hy
      change (if _ then _ else _) * Slices.indicator good e ≤ _
      simp [hx,hg,htimes,Slices.indicator]
    · change (if _ then _ else _) * Slices.indicator good e ≤ _
      simp only [Slices.indicator,Set.indicator_of_notMem hy,mul_zero]
      split_ifs <;> positivity
  · simp only [cellContribution,ite_eq_right hx,zero_mul]
    split_ifs <;> positivity

theorem ray_sample_le (r s : Bool) (x y m offset h : ℝ) (S : Finset ℤ)
    (hm : 0 < m) (hh : 0 < h) (hs : ∀ z ∈ S, 0 < offset+z*h ∧ offset+z*h ≤ 1) :
    (∑ z ∈ S, rayValue r s x y m (offset+z*h)) ≤
      (∫ t in (0:ℝ)..1, rayValue r s x y m t)/h + 541/10 := by
  classical
  let W (i j : Fin 6) := (pattern i j:ℝ)/10
  let L (i j : Fin 6) := max (endTime r s x y m i j - beginTime r s x y m i j) 0
  have cell (i j : Fin 6) :
      (∑ z ∈ S, cellContribution r s x y m (offset+z*h) i j) ≤ (L i j/h+1)*W i j := by
    let A := beginTime r s x y m i j
    let B := endTime r s x y m i j
    let D := S.filter (fun z : ℤ => A ≤ offset+z*h ∧ offset+z*h ≤ B)
    have hD := lattice_count D offset h A B hh (fun z hz => (mem_filter.mp hz).2)
    calc
      _ ≤ ∑ z ∈ S, if A ≤ offset+z*h ∧ offset+z*h ≤ B then W i j else 0 :=
        sum_le_sum (fun z hz => cell_point r s x y m _ i j hm (hs z hz).1 (hs z hz).2)
      _ = (D.card:ℝ)*W i j := by
        rw [← sum_filter]
        simp [D]
      _ ≤ _ := mul_le_mul_of_nonneg_right hD (by dsimp [W]; positivity)
  have hp : (∑ i, ∑ j, W i j) = 541/10 := by
    have ht : (∑ i, ∑ j,(pattern i j:ℝ)) = 541 := by exact_mod_cast pattern_total
    simp only [W,←sum_div,ht]
  have hsum : (∑ z ∈ S, rayValue r s x y m (offset+z*h)) =
      ∑ i, ∑ j, ∑ z ∈ S, cellContribution r s x y m (offset+z*h) i j := by
    change (∑ z ∈ S, ∑ i, ∑ j, cellContribution r s x y m (offset+z*h) i j) = _
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [hsum,ray_integral_cells r s x y hm]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => cell i j))).trans_eq
  change (∑ i, ∑ j, (L i j/h+1)*W i j) = (∑ i, ∑ j, L i j*W i j)/h + 541/10
  simp_rw [add_mul,one_mul,div_mul_eq_mul_div, sum_add_distrib,←sum_div]
  rw [hp]

end Wavefront.RaySamples
