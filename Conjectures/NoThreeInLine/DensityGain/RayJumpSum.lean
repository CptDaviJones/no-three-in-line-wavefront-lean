import Conjectures.NoThreeInLine.DensityGain.RayStripGeometry

/-! Signed jumps for the actual positive rays from RayStripGeometry. -/

open Finset MeasureTheory
open NoThreeInLineWavefront
namespace Wavefront.RayGeometry

def orient (b : Bool) : Fin 6 ≃ Fin 6 := if b then Fin.revPerm else Equiv.refl _

private theorem orient_edges (b : Bool) (i : Fin 6) :
    lower b (orient b i) = (i:ℝ)/6 ∧ upper b (orient b i) = ((i:ℝ)+1)/6 := by
  cases b <;> fin_cases i <;> norm_num [lower, upper, orient, Fin.revPerm, Fin.rev]

noncomputable def edge (x y m : ℝ) (j : ℕ) : ℝ := x + ((j:ℝ)/6-y)/m

/-- The first value in a column is switched on at the left endpoint. -/
noncomputable def cut (x y m L : ℝ) (J j : ℕ) : ℝ :=
  if j ≤ J then L else edge x y m j

/-- Original integer height, after reflecting the coordinates. Rows below
the initial row and beyond the top edge have height zero. -/
def rowHeight (r s : Bool) (i : Fin 6) (J j : ℕ) : ℝ :=
  if h : J ≤ j ∧ j < 6 then (pattern (orient r i) (orient s ⟨j,h.2⟩) : ℝ) else 0

def previous (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => f j

private theorem sum_jumps (n : ℕ) (f w : ℕ → ℝ) (hf : f n = 0) :
    (∑ j ∈ range n, f j * (w j - w (j+1))) =
      ∑ j ∈ range (n+1), (f j - previous f j)*w j := by
  simp_rw [mul_sub, sub_mul, sum_sub_distrib]
  rw [sum_range_succ (fun j => f j*w j), hf, zero_mul, add_zero]
  rw [sum_range_succ' (fun j => previous f j*w j)]
  simp [previous]

private theorem width_diff (L R a b : ℝ) (hab : max L a ≤ max L b) :
    max (min R b - max L a) 0 =
      Ray.remainingWidth L R a - Ray.remainingWidth L R b := by
  unfold Ray.remainingWidth
  simp only [min_def,max_def] at *
  split_ifs at * <;> grind

/-- Every genuine finite cell contribution is bounded by the difference
of two successive clipped tail lengths in the paper's enlarged strip. -/
private theorem one_cell_le (r s : Bool) (x y m start : ℝ) (J : ℕ) (i j : Fin 6)
    (hm : 0 < m) (hy : (J:ℝ)/6 ≤ y)
    (hstart : start ≤ x + Ray.entry x y (corner r) (corner s) m) :
    let L := max start ((i:ℝ)/6)
    let R := ((i:ℝ)+1)/6
    let len := max (endTime r s x y m (orient r i) (orient s j) -
        beginTime r s x y m (orient r i) (orient s j)) 0
    len * (pattern (orient r i) (orient s j):ℝ) ≤
      rowHeight r s i J j * (Ray.remainingWidth L R (cut x y m L J j) -
        Ray.remainingWidth L R (cut x y m L J (j.val+1))) := by
  intro L R len
  have hlo := (orient_edges r i).1
  have hhi := (orient_edges r i).2
  have hbot := (orient_edges s j).1
  have htop := (orient_edges s j).2
  let e := endTime r s x y m (orient r i) (orient s j)
  let b := beginTime r s x y m (orient r i) (orient s j)
  have hbeg : 0 ≤ b ∧ Ray.entry x y (corner r) (corner s) m ≤ b ∧
      (i:ℝ)/6-x ≤ b ∧ ((j:ℝ)/6-y)/m ≤ b := by
    dsimp [b, beginTime]
    rw [hlo, hbot]
    grind
  have hend : e ≤ R-x ∧ e ≤ (((j:ℝ)+1)/6-y)/m := by
    dsimp [e, endTime, R]
    rw [hhi, htop]
    grind
  by_cases hj : J ≤ j.val
  · have row : rowHeight r s i J j = pattern (orient r i) (orient s j) := by
      simp [rowHeight,hj,j.isLt]
    have next : cut x y m L J (j.val+1) = edge x y m (j.val+1) := by
      simp [cut, show ¬j.val+1 ≤ J by omega]
    rw [row, next, mul_comm len]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hL : L ≤ x+b := max_le (by linarith [hbeg.2.1]) (by linarith [hbeg.2.2.1])
    have hleft : max L (cut x y m L J j) ≤ x+b := by
      apply max_le hL
      dsimp [cut]
      split_ifs
      · exact hL
      · dsimp [edge]
        linarith [hbeg.2.2.2]
    have hright : e+x ≤ min R (edge x y m (j.val+1)) := by
      apply le_min (by linarith [hend.1])
      simp only [edge,Nat.cast_succ]
      linarith [hend.2]
    have hmon : max L (cut x y m L J j) ≤ max L (edge x y m (j.val+1)) := by
      apply max_le (le_max_left _ _)
      dsimp [cut]
      split_ifs
      · exact le_max_left _ _
      · apply le_trans _ (le_max_right _ _)
        dsimp [edge]
        gcongr; simp
    rw [← width_diff _ _ _ _ hmon]
    exact max_le_max_right _ (by change e-b ≤ _; linarith)
  · have hje : (j:ℝ)+1 ≤ J := by exact_mod_cast (show j.val+1 ≤ J by omega)
    have ht : (((j:ℝ)+1)/6-y)/m ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hm.le
    have hn : len = 0 := max_eq_right (by change e-b ≤ 0; linarith [hend.2,hbeg.1])
    simp [hn,rowHeight,hj]

noncomputable def jumpUpper (r s : Bool) (start : ℝ) (J : ℕ)
    (whereCut : Fin 6 → ℕ → ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j ∈ range 7,
    let h := rowHeight r s i J
    (h j - previous h j) *
      Ray.remainingWidth (max start ((i:ℝ)/6)) (((i:ℝ)+1)/6) (whereCut i j)

private theorem column_bound (g : Fin 6 → ℝ) (h w W : ℕ → ℝ) (h6 : h 6 = 0)
    (hc : ∀ j : Fin 6, 10*g j ≤ h j*(w j-w (j.val+1)))
    (hd : ∀ j < 7, (0 < h j-previous h j → w j ≤ W j) ∧
      (h j-previous h j < 0 → W j ≤ w j)) :
    10*(∑ j, g j) ≤ ∑ j ∈ range 7, (h j-previous h j)*W j := by
  calc
    _ = ∑ j : Fin 6, 10*g j := mul_sum ..
    _ ≤ ∑ j : Fin 6, h j*(w j-w (j.val+1)) := sum_le_sum (fun j _ => hc j)
    _ = ∑ j ∈ range 6, h j*(w j-w (j+1)) := Fin.sum_univ_eq_sum_range
      (fun j => h j*(w j-w (j+1))) 6
    _ = ∑ j ∈ range 7, (h j-previous h j)*w j := sum_jumps 6 h w h6
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have hB := hd j (mem_range.mp hj)
      rcases lt_trichotomy (h j-previous h j) 0 with hn | hz | hp
      · exact mul_le_mul_of_nonpos_left (hB.2 hn) hn.le
      · rw [hz, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hB.1 hp) hp.le

private theorem permute_sum (g : Fin 6 → Fin 6 → ℝ) (r s : Bool) :
    (∑ i, ∑ j, g i j) = ∑ i, ∑ j, g (orient r i) (orient s j) := by
  rw [Equiv.sum_comp (orient r) (fun i => ∑ j, g i (orient s j))]
  simp only [Equiv.sum_comp (orient s)]

private theorem cancel_ten (len w : ℝ) : 10*(len*(w/10)) = len*w := by ring

/-- Signed upper bound on the positive ray using a spatial-box lower
bound on the start and one crossing approximation per signed row jump.
For negative jumps only the ordering of the clipped widths is needed. -/
theorem ray_le_signed (r s : Bool) (x y m start : ℝ) (J : ℕ)
    (whereCut : Fin 6 → ℕ → ℝ) (hm : 0 < m) (hy : (J:ℝ)/6 ≤ y)
    (hstart : start ≤ x + Ray.entry x y (corner r) (corner s) m)
    (hcut : ∀ (i : Fin 6) (j : ℕ), j < 7 →
      let L := max start ((i:ℝ)/6)
      let R := ((i:ℝ)+1)/6
      let h := rowHeight r s i J
      let δ := h j - previous h j
      let realWidth := Ray.remainingWidth L R (cut x y m L J j)
      let boundWidth := Ray.remainingWidth L R (whereCut i j)
      (0 < δ → realWidth ≤ boundWidth) ∧ (δ < 0 → boundWidth ≤ realWidth)) :
    10 * (∫ t in (0:ℝ)..1, rayValue r s x y m t) ≤ jumpUpper r s start J whereCut := by
  rw [ray_integral_cells r s x y hm]
  let g (i j : Fin 6) := max (endTime r s x y m i j - beginTime r s x y m i j) 0 *
      ((pattern i j:ℝ)/10)
  change 10*(∑ i, ∑ j, g i j) ≤ _
  rw [permute_sum g r s, Finset.mul_sum]
  unfold jumpUpper
  apply sum_le_sum
  intro i _
  let L := max start ((i:ℝ)/6)
  let R := ((i:ℝ)+1)/6
  let w (j : ℕ) := Ray.remainingWidth L R (cut x y m L J j)
  let h := rowHeight r s i J
  apply column_bound (fun j => g (orient r i) (orient s j)) h w
    (fun j => Ray.remainingWidth L R (whereCut i j)) (by simp [h,rowHeight])
  · intro j
    dsimp only [g]
    rw [cancel_ten]
    exact one_cell_le r s x y m start J i j hm hy hstart
  · exact hcut i

end Wavefront.RayGeometry
