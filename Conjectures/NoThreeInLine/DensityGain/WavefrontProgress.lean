import Mathlib

/-!
# 三点不共线问题的波前扫描构造

本文件保留任务 L-no-three-in-line-density-gain 的阶段性引理。主要参考
Thomas Prellberg, *A discrete wavefront construction for the no-three-in-line
problem*, arXiv 2612.12629v1（2026-12-07）。六乘六矩阵、缩放思路、整数角风险界
以及随机扫描规则来自该文。下文给出其中若干步骤的形式化证明。

* `NoThreeInLineWavefront.total_mass` 对边长 6k 的整个格网精确求和。
* `Wavefront.GridLines.determinant_line_capacity` 对经过任意两个不同格点的直线
  证明缩放后总质量严格小于 1.99，使用整数行列式刻画共线。
* `Wavefront.PairRisk.pair_square_identity` 展开每条线的配对质量；
  `NoThreeInLineWavefront.signed_angular_bv` 计算正负互素斜率和的对数系数。
  `Wavefront.Slices.field_variation` 控制已扫描区域与权重格相交时的变化量。
* `Wavefront.Ray.strip_upper` 和 `Wavefront.Angular.energy_le_integer_certificate`
  将几何积分与分箱上界相连。应用于全部区域仍需逐箱验证与实际射线的对应关系。
* `Wavefront.Sweep.TrialTree.meanProduct_le` 控制共享试验乘子的乘积；
  `Wavefront.Sweep.StoppedWeight.stopped_estimate` 验证单点停止权重的期望。
* `Wavefront.densityGain_of_loss` 在给定合法输出的概率律和趋零的归一化损失后，
  给出冻结命题所需的固定增益 1/200。具体扫描的联合矩、取消概率与损失估计仍待完成。

使用 4.36.0 工具链和 Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842。
-/

section

namespace NoThreeInLineWavefront

-- The integer pattern and the angular constant are from Thomas Prellberg,
-- A discrete wavefront construction for the no-three-in-line problem,
-- arXiv 2612.12629v1, Sections 4 and 5.

def pattern : Fin 6 → Fin 6 → ℕ :=
  ![![0, 27, 28, 23, 22, 19], ![27, 31, 14, 12, 12, 21],
    ![28, 14, 5, 8, 10, 15], ![23, 12, 8, 7, 8, 12],
    ![22, 12, 10, 8, 7, 10], ![19, 21, 15, 12, 10, 9]]

theorem pattern_total : ∑ i, ∑ j, pattern i j = 541 := by decide

theorem pattern_bound : ∀ i j, pattern i j ≤ 31 := by decide

theorem pattern_row_sums : ∀ i, ∑ j, pattern i j ≤ 119 := by decide

theorem pattern_symmetric : ∀ i j, pattern i j = pattern j i := by decide

theorem pattern_rising_diagonals : ∀ d : Fin 11,
    (∑ i, ∑ j, if (i : Fin 6).val + 5 = (j : Fin 6).val + d.val
      then pattern i j else 0) ≤ 67 := by decide

theorem pattern_falling_diagonals : ∀ d : Fin 11,
    (∑ i, ∑ j, if (i : Fin 6).val + (j : Fin 6).val = d.val
      then pattern i j else 0) ≤ 87 := by decide

def cell {k : ℕ} (i : Fin (6 * k)) : Fin 6 := finProdFinEquiv.symm i |>.1

theorem cell_index {k : ℕ} (i : Fin (6 * k)) : (cell i).val = i.val / k := rfl

theorem midpoint_cell {k : ℕ} (hk : 0 < k) (i : Fin (6 * k)) :
    ⌊6 * (((i.val : ℝ) + 1 / 2) / (6 * (k : ℝ)))⌋₊ = (cell i).val := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have hscale : 6 * (((i.val : ℝ) + 1 / 2) / (6 * (k : ℝ))) =
      ((i.val : ℝ) + 1 / 2) / k := by field_simp
  have hmid : ⌊(i.val : ℝ) + 1 / 2⌋₊ = i.val := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  rw [hscale, Nat.floor_div_natCast, hmid, cell_index]

private theorem sum_cells {k : ℕ} (f : Fin 6 → ℝ) :
    (∑ i : Fin (6 * k), f (cell i)) = k * ∑ a, f a := by
  have he := (finProdFinEquiv.symm : Fin (6 * k) ≃ Fin 6 × Fin k).sum_comp
    (fun z : Fin 6 × Fin k => f z.1)
  simpa [cell, Fintype.sum_prod_type, ← Finset.mul_sum] using he

noncomputable def siteMass (s : ℝ) (k : ℕ) (i j : Fin (6 * k)) : ℝ :=
  s * pattern (cell i) (cell j) / (10 * (6 * (k : ℝ)))

theorem total_mass (s : ℝ) (k : ℕ) (hk : 0 < k) :
    (∑ i, ∑ j, siteMass s k i j) = (541 * s / 360) * (6 * (k : ℝ)) := by
  have htotal : (∑ i, ∑ j, (pattern i j : ℝ)) = 541 := by
    exact_mod_cast pattern_total
  have hsum : (∑ i : Fin (6 * k), ∑ j : Fin (6 * k),
      (pattern (cell i) (cell j) : ℝ)) = (k : ℝ) * (k * 541) := by
    have hinner (i : Fin 6) :
        (∑ j : Fin (6 * k), (pattern i (cell j) : ℝ)) = k * ∑ j, (pattern i j : ℝ) :=
      sum_cells (fun j => (pattern i j : ℝ))
    simp only [hinner]
    rw [sum_cells (fun i => (k : ℝ) * ∑ j, (pattern i j : ℝ))]
    rw [← Finset.mul_sum, htotal]
  simp only [siteMass, ← Finset.sum_div, ← Finset.mul_sum, hsum]
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp
  ring

noncomputable def scale : ℝ := 1001503438 / 1000000000

noncomputable def angularBound : ℝ := 12678736196647 / 3865470566400

noncomputable def epsilon : ℝ := 1 / 10000000000

theorem scale_admissible :
    1 ≤ scale ∧ 0 < epsilon ∧ epsilon < 1 / 100 ∧
      scale * (119 / 60) < 2 - epsilon ∧
      3 * scale ^ 2 * angularBound / Real.pi ^ 2 < 1 - 2 * epsilon := by
  refine ⟨by norm_num [scale], by norm_num [epsilon], by norm_num [epsilon],
    by norm_num [scale, epsilon], ?_⟩
  apply (div_lt_iff₀ (sq_pos_of_pos Real.pi_pos)).mpr
  have hpi : (3.14159265 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d20
  calc
    3 * scale ^ 2 * angularBound < (1 - 2 * epsilon) * (3.14159265 : ℝ) ^ 2 := by
      norm_num [scale, epsilon, angularBound]
    _ < (1 - 2 * epsilon) * Real.pi ^ 2 := by
      gcongr
      norm_num [epsilon]

theorem mass_margin (k : ℕ) (hk : 0 < k) :
    (1.5050371 : ℝ) * (6 * (k : ℝ)) < ∑ i, ∑ j, siteMass scale k i j := by
  rw [total_mass _ _ hk]
  apply mul_lt_mul_of_pos_right _ (by positivity)
  norm_num [scale]

end NoThreeInLineWavefront

end

section

/-! Axis-parallel line masses for the array in §4 of Thomas Prellberg,
*A discrete wavefront construction for the no-three-in-line problem*
(arXiv:2612.12629v1, equation (10)). -/

namespace PrellbergAxis

abbrev entry := NoThreeInLineWavefront.pattern

def axisTotals : Fin 6 → ℕ := ![119, 117, 80, 70, 69, 86]

private theorem rowSums : ∀ i, ∑ j, entry i j = axisTotals i := by decide

private theorem columnSums : ∀ j, ∑ i, entry i j = axisTotals j := by decide

private theorem axisTotals_le : ∀ i, axisTotals i ≤ 119 := by decide

/-- In the grid of side `6*k`, the block index is the quotient by `k`. -/
def block {k : ℕ} (x : Fin (6 * k)) : Fin 6 :=
  (finProdFinEquiv.symm x : Fin 6 × Fin k).1

noncomputable def mass {k : ℕ} (s : ℝ) (x y : Fin (6 * k)) : ℝ :=
  s / (60 * k) * entry (block x) (block y)

private theorem blockSum {k : ℕ} (hk : 0 < k) (s : ℝ) (f : Fin 6 → ℕ) :
    (∑ x : Fin (6 * k), s / (60 * k) * f (block x)) =
      s / 60 * (∑ i, f i : ℕ) := by
  have hr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [← Finset.mul_sum]
  have expand : (∑ x : Fin (6 * k), (f (block x) : ℝ)) =
      ∑ z : Fin 6 × Fin k, (f z.1 : ℝ) :=
    Equiv.sum_comp finProdFinEquiv.symm (fun z : Fin 6 × Fin k => (f z.1 : ℝ))
  rw [expand, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Nat.cast_sum]
  field_simp

/-- Each horizontal and vertical line has an exact mass determined by its block index. -/
theorem exact_axis_masses {k : ℕ} (hk : 0 < k) (s : ℝ) (a : Fin (6 * k)) :
    (∑ x : Fin (6 * k), mass s a x) = s / 60 * axisTotals (block a) ∧
    (∑ x : Fin (6 * k), mass s x a) = s / 60 * axisTotals (block a) := by
  constructor
  · simpa only [mass, rowSums] using blockSum hk s (entry (block a))
  · simpa only [mass, columnSums] using blockSum hk s (fun i => entry i (block a))

/-- Uniform capacity margin for all axis-parallel grid lines, including the scaling in §5. -/
theorem axis_capacity {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s)
    (hscale : s ≤ 501 / 500) (a : Fin (6 * k)) :
    (∑ x : Fin (6 * k), mass s a x) < 199 / 100 ∧
    (∑ x : Fin (6 * k), mass s x a) < 199 / 100 := by
  obtain ⟨hrow, hcol⟩ := exact_axis_masses hk s a
  rw [hrow, hcol, and_self]
  have hb : (axisTotals (block a) : ℝ) ≤ 119 := by exact_mod_cast axisTotals_le (block a)
  calc
    _ ≤ s / 60 * 119 := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ (501 / 500 : ℝ) / 60 * 119 := by linarith
    _ < 199 / 100 := by norm_num

/-- Integer parameters on an affine grid line. -/
def linePoint (p v : ℤ × ℤ) (t : ℤ) : ℤ × ℤ :=
  (p.1 + v.1 * t, p.2 + v.2 * t)

def inGrid (n : ℕ) (q : ℤ × ℤ) : Prop :=
  (0 ≤ q.1 ∧ q.1 < n) ∧ (0 ≤ q.2 ∧ q.2 < n)

def gridSite {n : ℕ} (q : ℤ × ℤ) (h : inGrid n q) : Fin n × Fin n :=
  (⟨q.1.toNat, by have := h.1; omega⟩, ⟨q.2.toNat, by have := h.2; omega⟩)

private theorem separated_count {k : ℕ} (T : Finset ℤ) (b d : ℤ) (hd : 2 ≤ |d|)
    (hg : ∀ t ∈ T, 0 ≤ b + d * t ∧ b + d * t < (6 * k : ℕ)) :
    T.card ≤ 3 * k := by
  let bucket (t : ℤ) := (b + d * t).toNat / 2
  have maps : Set.MapsTo bucket T (Finset.range (3*k)) := by
    intro t ht
    have := hg t ht
    apply Finset.mem_range.mpr
    dsimp [bucket]
    omega
  have inj : (T : Set ℤ).InjOn bucket := by
    intro t ht u hu heq
    have hgt := hg t ht
    have hgu := hg u hu
    dsimp [bucket] at heq
    by_contra hne
    have hdiff : 1 ≤ |t-u| := by
      have hpos := abs_pos.mpr (sub_ne_zero.mpr hne)
      omega
    have hsep : 2 ≤ |d * (t-u)| := by
      rw [abs_mul]
      simpa using mul_le_mul hd hdiff (by norm_num : (0 : ℤ) ≤ 1) (abs_nonneg d)
    rw [show d*(t-u) = (b+d*t) - (b+d*u) by ring] at hsep
    rw [le_abs] at hsep
    omega
  simpa using Finset.card_le_card_of_injOn bucket maps inj

/-- Every finite set of integer parameters yielding grid sites on a line of height
at least two has at most half the side length in sites. -/
theorem tallLine_count {k : ℕ} (p v : ℤ × ℤ) (T : Finset ℤ)
    (htall : 2 ≤ max |v.1| |v.2|) (hg : ∀ t ∈ T, inGrid (6*k) (linePoint p v t)) :
    T.card ≤ 3 * k := by
  rcases le_max_iff.mp htall with hx | hy
  · exact separated_count T p.1 v.1 hx (fun t ht => (hg t ht).1)
  · exact separated_count T p.2 v.2 hy (fun t ht => (hg t ht).2)

private theorem entry_le : ∀ i j, entry i j ≤ 31 := by decide

/-- Sum of the integer array entries on an arbitrary subset of such a line. -/
theorem tallLine_weight {k : ℕ} (p v : ℤ × ℤ) (T : Finset ℤ)
    (htall : 2 ≤ max |v.1| |v.2|) (hg : ∀ t ∈ T, inGrid (6*k) (linePoint p v t)) :
    (∑ t : T, let q := gridSite (linePoint p v t) (hg t t.property)
      entry (block q.1) (block q.2)) ≤ 93 * k := by
  calc
    _ ≤ ∑ _t : T, (31 : ℕ) := Finset.sum_le_sum (fun _ _ => entry_le _ _)
    _ = T.card * 31 := by simp
    _ ≤ 93 * k := by have := tallLine_count p v T htall hg; omega

/-- After applying the paper's scaling, the mass on every such line is at most 1.5531. -/
theorem tallLine_capacity {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s)
    (hscale : s ≤ 501 / 500) (p v : ℤ × ℤ) (T : Finset ℤ)
    (htall : 2 ≤ max |v.1| |v.2|) (hg : ∀ t ∈ T, inGrid (6*k) (linePoint p v t)) :
    (∑ t : T, let q := gridSite (linePoint p v t) (hg t t.property)
      mass s q.1 q.2) ≤ 15531 / 10000 := by
  let w (t : T) :=
    let q := gridSite (linePoint p v t) (hg t t.property)
    entry (block q.1) (block q.2)
  change (∑ t : T, s / (60 * k) * (w t : ℝ)) ≤ _
  rw [← Finset.mul_sum]
  have hw : (∑ t : T, (w t : ℝ)) ≤ 93 * (k : ℝ) := by
    exact_mod_cast tallLine_weight p v T htall hg
  have hr : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc
    _ ≤ s / (60 * k) * (93 * k) := mul_le_mul_of_nonneg_left hw (by positivity)
    _ = s * 31 / 20 := by field_simp; ring
    _ ≤ 15531 / 10000 := by linarith

end PrellbergAxis

end

section

/-! Discrete diagonal line bounds for the matrix of Prellberg, arXiv:2612.12629v1, §4. -/

namespace NoThreeInLineWavefront

/-- Extend a matrix row to integer block indices by zero. -/
def rowEntry (i : Fin 6) (j : ℤ) : ℕ :=
  if h : 0 ≤ j ∧ j < 6 then pattern i ⟨j.toNat, by omega⟩ else 0

private theorem bounded_diagonals :
    (∀ t : Fin 11, ∑ i : Fin 6, rowEntry i ((t : ℤ) - 5 + i) ≤ 67) ∧
    (∀ t : Fin 11, ∑ i : Fin 6, rowEntry i ((t : ℤ) - i) ≤ 87) := by
  decide

theorem positive_diagonal_bound (b : ℤ) :
    ∑ i : Fin 6, rowEntry i (b + i) ≤ 67 := by
  by_cases hb : -5 ≤ b ∧ b ≤ 5
  · let t : Fin 11 := ⟨(b+5).toNat, by omega⟩
    have ht : (t : ℤ) - 5 = b := by dsimp [t]; omega
    simpa only [ht] using bounded_diagonals.1 t
  · suffices ∑ i : Fin 6, rowEntry i (b + i) = 0 by omega
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    simp [rowEntry, show ¬ (0 ≤ b + (i : ℤ) ∧ b + i < 6) by omega]

theorem negative_diagonal_bound (b : ℤ) :
    ∑ i : Fin 6, rowEntry i (b - i) ≤ 87 := by
  by_cases hb : 0 ≤ b ∧ b ≤ 10
  · let t : Fin 11 := ⟨b.toNat, by omega⟩
    have ht : (t : ℤ) = b := by dsimp [t]; omega
    simpa only [ht] using bounded_diagonals.2 t
  · suffices ∑ i : Fin 6, rowEntry i (b - i) = 0 by omega
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    exact dite_eq_right (show ¬ (0 ≤ b - (i : ℤ) ∧ b - i < 6) by omega)

/-- The numerator of the point weight, extended by zero above and below the board. -/
def columnWeight {k : ℕ} (x : Fin (6*k)) (y : ℤ) : ℕ :=
  rowEntry (cell x) (y / k)

theorem columnWeight_on_board {k : ℕ} (x y : Fin (6*k)) :
    columnWeight x (y : ℤ) = pattern (cell x) (cell y) := by
  have hidx : (y : ℤ) / k = (cell y : ℤ) := by rw [cell_index]; rfl
  have hi := (cell y).isLt
  simp [columnWeight, hidx, rowEntry, show (cell y : ℤ) < 6 by omega]

theorem columnWeight_off_board {k : ℕ} (hk : 0 < k) (x : Fin (6*k)) (y : ℤ)
    (h : y < 0 ∨ 6 * (k : ℤ) ≤ y) : columnWeight x y = 0 := by
  have hpos : (0 : ℤ) < k := by exact_mod_cast hk
  have hn : ¬ (0 ≤ y / (k : ℤ) ∧ y / (k : ℤ) < 6) := by
    rcases h with hlo | hhi
    · have := Int.ediv_neg_of_neg_of_pos hlo hpos
      omega
    · have := Int.le_ediv_of_mul_le hpos hhi
      omega
  simp [columnWeight, rowEntry, hn]

private theorem integer_line_bound {k : ℕ} (hk : 0 < k) (m b : ℤ) (C : ℕ)
    (hc : ∀ t : ℤ, ∑ i : Fin 6, rowEntry i (t + m*i) ≤ C) :
    ∑ x : Fin (6*k), columnWeight x (b + m*x) ≤ k*C := by
  have hkz : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  let g := fun z : Fin 6 × Fin k => columnWeight (finProdFinEquiv z)
    (b + m * ((finProdFinEquiv z).val : ℤ))
  have split : (∑ x : Fin (6*k), columnWeight x (b + m*x)) = ∑ z, g z := by
    exact ((finProdFinEquiv : Fin 6 × Fin k ≃ Fin (6*k)).sum_comp
      (fun x => columnWeight x (b + m*x))).symm
  have step (i : Fin 6) (r : Fin k) :
      g (i,r) = rowEntry i ((b + m*r) / k + m*i) := by
    have hi : cell (finProdFinEquiv (i,r)) = i := by
      simp [cell]
    have hx : ((finProdFinEquiv (i,r)).val : ℤ) = (r : ℤ) + (k : ℤ) * i := by
      simp [finProdFinEquiv_apply_val]
    dsimp only [g, columnWeight]
    rw [hi, hx]
    have heq : b + m * ((r : ℤ) + k*i) = (b + m*r) + (m*i)*k := by ring
    rw [heq, Int.add_mul_ediv_right _ _ hkz]
  rw [split, Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ ≤ ∑ _r : Fin k, C := Finset.sum_le_sum (fun r _ => by simpa only [step] using hc ((b + m*r) / k))
    _ = _ := by simp

/-- Every lattice diagonal of slope one on the board of side `6*k`. -/
theorem positive_line_weight {k : ℕ} (hk : 0 < k) (b : ℤ) :
    ∑ x : Fin (6*k), columnWeight x (b + x) ≤ 67*k := by
  simpa only [one_mul, Nat.mul_comm k 67] using
    integer_line_bound hk 1 b 67 (by simpa only [one_mul] using positive_diagonal_bound)

/-- Every lattice diagonal of slope minus one, including arbitrary integer intercepts. -/
theorem negative_line_weight {k : ℕ} (hk : 0 < k) (b : ℤ) :
    ∑ x : Fin (6*k), columnWeight x (b - x) ≤ 87*k := by
  simpa only [neg_one_mul, ← sub_eq_add_neg, Nat.mul_comm k 87] using
    integer_line_bound hk (-1) b 87 (by
      simpa only [neg_one_mul, ← sub_eq_add_neg] using negative_diagonal_bound)

end NoThreeInLineWavefront

end

section

/-! Line-load estimates on the square of side `6*k` for Prellberg's six-cell pattern. -/

namespace NoThreeInLineWavefront

open PrellbergAxis (inGrid linePoint gridSite)

private theorem partial_sum_bound {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (hf : Function.Injective f) (w : B → ℕ) :
    ∑ a, w (f a) ≤ ∑ b, w b := by
  calc
    _ = ∑ b ∈ Finset.univ.image f, w b := (Finset.sum_image hf.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem array_axis_bound {k : ℕ}
    (f : Fin 6 → ℕ) (hf : ∑ j, f j ≤ 119) :
    ∑ x : Fin (6*k), f (cell x) ≤ 119*k := by
  have h := (finProdFinEquiv.symm : Fin (6*k) ≃ Fin 6 × Fin k).sum_comp
    (fun z : Fin 6 × Fin k => f z.1)
  have ht : ∑ x : Fin (6*k), f (cell x) = k * ∑ i, f i := by
    simpa [cell, Fintype.sum_prod_type, ← Finset.mul_sum] using h
  rw [ht, Nat.mul_comm 119]
  exact Nat.mul_le_mul_left k hf

private theorem param_injective {n : ℕ} {T : Finset ℤ} (f : T → Fin n) (p d : ℤ)
    (hd : d ≠ 0) (h : ∀ t : T, (f t : ℤ) = p + d*t) : Function.Injective f := by
  intro t u he
  have eq := congrArg (fun x : Fin n => (x : ℤ)) he
  change (f t : ℤ) = (f u : ℤ) at eq
  rw [h, h] at eq
  exact Subtype.ext (mul_left_cancel₀ hd (add_left_cancel eq))

/-- Every finite collection of grid points on an integer-parametrized line has
total array weight at most the maximum full row, `119*k`. -/
theorem all_line_weight {k : ℕ} (hk : 0 < k) (p v : ℤ × ℤ) (T : Finset ℤ)
    (hv : v ≠ (0,0)) (hg : ∀ t ∈ T, inGrid (6*k) (linePoint p v t)) :
    (∑ t : T, let q := gridSite (linePoint p v t) (hg t t.property)
      pattern (cell q.1) (cell q.2)) ≤ 119*k := by
  by_cases hh : 2 ≤ max |v.1| |v.2|
  · have h := PrellbergAxis.tallLine_weight p v T hh hg
    exact h.trans (by omega)
  let x (t : T) := (gridSite (linePoint p v t) (hg t t.property)).1
  let y (t : T) := (gridSite (linePoint p v t) (hg t t.property)).2
  have hx (t : T) : (x t : ℤ) = p.1 + v.1*t := Int.toNat_of_nonneg (hg t t.property).1.1
  have hy (t : T) : (y t : ℤ) = p.2 + v.2*t := Int.toNat_of_nonneg (hg t t.property).2.1
  change ∑ t : T, pattern (cell (x t)) (cell (y t)) ≤ 119*k
  rcases T.eq_empty_or_nonempty with hT | ⟨t0,ht0⟩
  · subst T; simp
  let a : T := ⟨t0,ht0⟩
  by_cases hvx : v.1 = 0
  · have hvy : v.2 ≠ 0 := fun hy0 => hv (Prod.ext hvx hy0)
    have hfixed (t : T) : x t = x a := by
      apply Fin.ext
      have h : (x t : ℤ) = (x a : ℤ) := by simp [hx, hvx]
      exact_mod_cast h
    calc
      _ = ∑ t : T, pattern (cell (x a)) (cell (y t)) :=
        Finset.sum_congr rfl fun t _ => by rw [hfixed t]
      _ ≤ _ := (partial_sum_bound y (param_injective y _ _ hvy hy)
        (fun j => pattern (cell (x a)) (cell j))).trans
          (array_axis_bound _ (pattern_row_sums _))
  by_cases hvy : v.2 = 0
  · have hfixed (t : T) : y t = y a := by
      apply Fin.ext
      have h : (y t : ℤ) = (y a : ℤ) := by simp [hy, hvy]
      exact_mod_cast h
    have cols : ∀ j, ∑ i, pattern i j ≤ 119 := by decide
    calc
      _ = ∑ t : T, pattern (cell (x t)) (cell (y a)) :=
        Finset.sum_congr rfl fun t _ => by rw [hfixed t]
      _ ≤ _ := (partial_sum_bound x (param_injective x _ _ hvx hx)
        (fun i => pattern (cell i) (cell (y a)))).trans
          (array_axis_bound _ (cols _))
  have hxs : -1 ≤ v.1 ∧ v.1 ≤ 1 := abs_le.mp (by omega)
  have hys : -1 ≤ v.2 ∧ v.2 ≤ 1 := abs_le.mp (by omega)
  have hinj := param_injective x _ _ hvx hx
  rcases (show v.1 = v.2 ∨ v.1 = -v.2 by omega) with he | he
  · let b := p.2 - p.1
    have hline (t : T) : b + (x t : ℤ) = y t := by dsimp [b]; rw [hx, hy, he]; ring
    calc
      _ = ∑ t : T, columnWeight (x t) (b + x t) :=
        Finset.sum_congr rfl fun t _ => by rw [hline, columnWeight_on_board]
      _ ≤ _ := (partial_sum_bound x hinj (fun j => columnWeight j (b + j))).trans
        ((positive_line_weight hk b).trans (by omega))
  · let b := p.2 + p.1
    have hline (t : T) : b - (x t : ℤ) = y t := by dsimp [b]; rw [hx, hy, he]; ring
    calc
      _ = ∑ t : T, columnWeight (x t) (b - x t) :=
        Finset.sum_congr rfl fun t _ => by rw [hline, columnWeight_on_board]
      _ ≤ _ := (partial_sum_bound x hinj (fun j => columnWeight j (b - j))).trans
        ((negative_line_weight hk b).trans (by omega))

/-- First capacity inequality in Prellberg's ordered sweep criterion for all
positive board sides divisible by six, even for subsets of a line. -/
theorem all_line_capacity {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s)
    (hscale : s ≤ 501/500) (p v : ℤ × ℤ) (T : Finset ℤ) (hv : v ≠ (0,0))
    (hg : ∀ t ∈ T, inGrid (6*k) (linePoint p v t)) :
    (∑ t : T, let q := gridSite (linePoint p v t) (hg t t.property)
      siteMass s k q.1 q.2) < 199/100 := by
  let w (t : T) :=
    let q := gridSite (linePoint p v t) (hg t t.property)
    pattern (cell q.1) (cell q.2)
  have hw : (∑ t : T, (w t : ℝ)) ≤ 119*(k : ℝ) := by exact_mod_cast all_line_weight hk p v T hv hg
  change (∑ t : T, s * (w t : ℝ) / (10 * (6 * (k : ℝ)))) < _
  rw [← Finset.sum_div, ← Finset.mul_sum]
  apply (div_lt_iff₀ (by positivity)).mpr
  calc
    _ ≤ s * (119 * (k : ℝ)) := mul_le_mul_of_nonneg_left hw hs
    _ ≤ (501 / 500 : ℝ) * (119 * k) := mul_le_mul_of_nonneg_right hscale (by positivity)
    _ < _ := by nlinarith [show 0 < (k : ℝ) by exact_mod_cast hk]

end NoThreeInLineWavefront

end

section

namespace Wavefront.GridLines
open PrellbergAxis NoThreeInLineWavefront

/-- Every lattice point on the determinant line through two distinct lattice
points has an integer parameter on a single primitive direction. -/
theorem parametrization (p q : ℤ × ℤ) (hpq : p ≠ q) :
    ∃ (v : ℤ × ℤ) (coord : ℤ × ℤ → ℤ), v ≠ (0,0) ∧ Int.gcd v.1 v.2 = 1 ∧
      ∀ z : ℤ × ℤ,
        (q.1-p.1)*(z.2-p.2) = (q.2-p.2)*(z.1-p.1) →
        linePoint p v (coord z) = z := by
  have hg : 0 < Int.gcd (q.1-p.1) (q.2-p.2) := by
    by_cases h : q.1 - p.1 = 0
    · have h' : q.2 - p.2 ≠ 0 := by
        intro he
        exact hpq (Prod.ext (by omega) (by omega))
      rw [h, Int.gcd_zero_left]
      exact Int.natAbs_pos.mpr h'
    · exact Int.gcd_pos_of_ne_zero_left _ h
  obtain ⟨g, u, v, hg', huv, hx, hy⟩ := Int.exists_gcd_one' hg
  obtain ⟨a,b,hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr huv
  refine ⟨(u,v), fun z => a*(z.1-p.1)+b*(z.2-p.2), ?_, huv, ?_⟩
  · intro hn
    have hu := congrArg Prod.fst hn
    have hv := congrArg Prod.snd hn
    change u = 0 at hu
    change v = 0 at hv
    simp [hu,hv] at hab
  intro z hz
  have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg'.ne'
  rw [hx,hy] at hz
  have hdet : u * (z.2-p.2) = v * (z.1-p.1) := by
    apply mul_left_cancel₀ hg0
    linear_combination hz
  apply Prod.ext
  · change p.1 + u*(a*(z.1-p.1) + b*(z.2-p.2)) = z.1
    linear_combination (z.1-p.1) * hab + b*hdet
  · change p.2 + v*(a*(z.1-p.1) + b*(z.2-p.2)) = z.2
    linear_combination (z.2-p.2) * hab - a*hdet

/-- The first hypothesis of the ordered sweep's density criterion, on the grids
of side 6k. S is specified only by the determinant test, in the coordinates
used by the frozen problem. -/
theorem determinant_line_capacity {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s)
    (hscale : s ≤ 501/500) (p q : ℤ × ℤ) (hpq : p ≠ q)
    (S : Finset (ℤ × ℤ)) (hg : ∀ z ∈ S, inGrid (6*k) z)
    (hline : ∀ z ∈ S, (q.1-p.1)*(z.2-p.2) = (q.2-p.2)*(z.1-p.1)) :
    (∑ z : S, let w := gridSite z.val (hg _ z.property)
      siteMass s k w.1 w.2) < 199/100 := by
  obtain ⟨v, coord, hv, _, hcoord⟩ := parametrization p q hpq
  let T := S.image coord
  have hpt (z : S) : linePoint p v (coord z.val) = z.val := hcoord _ (hline _ z.property)
  have hon (t : T) : linePoint p v t.val ∈ S := by
    obtain ⟨z,hz,he⟩ := Finset.mem_image.mp t.property
    rw [← he, hcoord z (hline z hz)]
    exact hz
  have hpar (t) (ht : t ∈ T) : inGrid (6*k) (linePoint p v t) := hg _ (hon ⟨t,ht⟩)
  let e : S ≃ T := {
    toFun := fun z => ⟨coord z.val, Finset.mem_image_of_mem _ z.property⟩
    invFun := fun t => ⟨linePoint p v t.val, hon t⟩
    left_inv := fun z => Subtype.ext (hpt z)
    right_inv := by
      intro t
      apply Subtype.ext
      obtain ⟨z,hz,he⟩ := Finset.mem_image.mp t.property
      change coord (linePoint p v t.val) = t.val
      rw [← he, hcoord z (hline z hz)]
  }
  have heq : (∑ z : S, let w := gridSite z.val (hg _ z.property)
      siteMass s k w.1 w.2) = ∑ t : T, let w := gridSite (linePoint p v t.val) (hpar _ t.property)
      siteMass s k w.1 w.2 := by
    apply Fintype.sum_equiv e
    intro z
    dsimp [e]
    simp only [hpt z]
  exact heq.trans_lt (all_line_capacity hk hs hscale p v T hv hpar)

end Wavefront.GridLines

end

section

/-! The exact finite pair count preceding equation (11) in Prellberg §4. -/
namespace Wavefront.PairRisk

abbrev Point := ℤ × ℤ

def direction (v a : Point) : Option ℚ :=
  if a.1 = v.1 then none else some ((a.2-v.2 : ℤ) / (a.1-v.1 : ℤ) : ℚ)

theorem same_direction_iff (v a b : Point) (ha : a ≠ v) (hb : b ≠ v) :
    direction v a = direction v b ↔
      (a.1-v.1)*(b.2-v.2) = (a.2-v.2)*(b.1-v.1) := by
  by_cases hx : a.1 = v.1 <;> by_cases hy : b.1 = v.1
  · simp [direction,hx,hy]
  · have hya : a.2 ≠ v.2 := fun h => ha (Prod.ext hx h)
    simp [direction,hx,hy,sub_ne_zero.mpr hya,sub_ne_zero.mpr hy]
  · have hyb : b.2 ≠ v.2 := fun h => hb (Prod.ext hy h)
    simp [direction,hx,hy,sub_ne_zero.mpr hyb,sub_ne_zero.mpr hx]
  · have hx' : ((a.1-v.1:ℤ):ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx
    have hy' : ((b.1-v.1:ℤ):ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hy
    simp only [direction,ite_eq_right hx,ite_eq_right hy,Option.some.injEq,div_eq_div_iff hx' hy']
    constructor <;> intro h
    · exact_mod_cast (show ((a.1-v.1:ℤ):ℚ) * (b.2-v.2:ℤ) =
          (a.2-v.2:ℤ) * (b.1-v.1:ℤ) by linarith only [h])
    · exact_mod_cast (show (a.2-v.2)*(b.1-v.1) = (b.2-v.2)*(a.1-v.1) by linarith only [h])

variable {ι δ : Type*} [DecidableEq δ]

def lineMass (d : δ) (dir : ι → δ) (w : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: rest => (if dir i = d then w i else 0) + lineMass d dir w rest

/-- Every unordered pair is counted once, at whichever endpoint is first
in the supplied list of earlier sites. -/
def earlierPairs (dir : ι → δ) (w : ι → ℝ) : List ι → ℝ
  | [] => 0
  | i :: rest => w i * lineMass (dir i) dir w rest + earlierPairs dir w rest

theorem pair_square_identity (D : Finset δ) (dir : ι → δ) (w : ι → ℝ)
    (l : List ι) (hD : ∀ i ∈ l, dir i ∈ D) :
    2 * earlierPairs dir w l + (l.map (fun i => (w i)^2)).sum =
      ∑ d ∈ D, (lineMass d dir w l)^2 := by
  induction l with
  | nil => simp [earlierPairs, lineMass]
  | cons i l ih =>
    have hmem : dir i ∈ D := hD i (by simp)
    have htail := ih (fun j hj => hD j (by simp [hj]))
    have hs (d : δ) :
        (lineMass d dir w (i::l))^2 = (lineMass d dir w l)^2 +
          if dir i = d then 2*w i*lineMass (dir i) dir w l + (w i)^2 else 0 := by
      by_cases h : dir i = d
      · subst d
        simp [lineMass]
        ring
      · simp [lineMass,h]
    simp_rw [hs]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hmem, ← htail]
    simp only [earlierPairs, List.map_cons, List.sum_cons]
    ring

theorem pair_mass_le (D : Finset δ) (dir : ι → δ) (w : ι → ℝ)
    (l : List ι) (hD : ∀ i ∈ l, dir i ∈ D) :
    earlierPairs dir w l ≤ (∑ d ∈ D, (lineMass d dir w l)^2) / 2 := by
  have hsum : 0 ≤ (l.map fun i => (w i)^2).sum := by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _
  linarith [pair_square_identity D dir w l hD]

end Wavefront.PairRisk

end

section

namespace NoThreeInLineWavefront

-- Finite primitive-direction sums used in Section 4, equation (11), of
-- Thomas Prellberg, A discrete wavefront construction for the
-- no-three-in-line problem, arXiv 2612.12629v1.

open Finset
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem moebius_filter (b h : ℕ) (hh : 0 < h) :
    (∑ d ∈ h.divisors with d ∣ b, (μ d : ℝ)) = if b.Coprime h then 1 else 0 := by
  have he : h.divisors.filter (· ∣ b) = (b.gcd h).divisors := by
    ext d
    have hg : b.gcd h ≠ 0 := (Nat.gcd_pos_of_pos_right b hh).ne'
    simp [Nat.mem_divisors, Nat.dvd_gcd_iff, hh.ne', hg, and_comm]
  rw [he]
  change (∑ d ∈ (b.gcd h).divisors, (μ : ArithmeticFunction ℝ) d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.coe_moebius_mul_coe_zeta,
    ArithmeticFunction.one_apply]

private theorem sum_multiples (h d : ℕ) (hd : 0 < d) (W : ℕ → ℝ) :
    (∑ b ∈ Icc 0 h with d ∣ b, W b) =
      ∑ a ∈ Icc 0 (h / d), W (d * a) := by
  have he : (Icc 0 h).filter (d ∣ ·) = (Icc 0 (h / d)).image (d * ·) := by
    ext b
    simp only [mem_filter, mem_Icc, Nat.zero_le, true_and, mem_image]
    constructor
    · rintro ⟨hb, ⟨a, rfl⟩⟩
      exact ⟨a, (Nat.le_div_iff_mul_le hd).2 (by simpa [Nat.mul_comm] using hb), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).1 ha, dvd_mul_right _ _⟩
  rw [he]
  apply sum_image
  intro i _ j _ hij
  exact (Nat.mul_left_cancel hd hij)

theorem primitive_slice (h : ℕ) (hh : 0 < h) (W : ℕ → ℝ) :
    (∑ b ∈ Icc 0 h with b.Coprime h, W b) =
      ∑ d ∈ h.divisors, (μ d : ℝ) * ∑ a ∈ Icc 0 (h / d), W (d * a) := by
  rw [sum_filter]
  calc
    (∑ b ∈ Icc 0 h, if b.Coprime h then W b else 0) =
        ∑ b ∈ Icc 0 h, (∑ d ∈ h.divisors with d ∣ b, (μ d : ℝ)) * W b := by
      apply sum_congr rfl
      intro b _
      rw [moebius_filter b h hh]
      split <;> simp
    _ = ∑ d ∈ h.divisors, ∑ b ∈ Icc 0 h with d ∣ b, (μ d : ℝ) * W b := by
      simp_rw [sum_mul, sum_filter]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [← mul_sum, sum_multiples _ _ (Nat.pos_of_mem_divisors hd)]

noncomputable def angularSample (g : ℝ → ℝ) (h : ℕ) : ℝ :=
  ∑ b ∈ Icc 0 h, g ((b : ℝ) / h)

theorem primitive_slope_inversion (g : ℝ → ℝ) (h : ℕ) (hh : 0 < h) :
    (∑ b ∈ Icc 0 h with b.Coprime h, g ((b : ℝ) / h)) =
      ∑ d ∈ h.divisors, (μ d : ℝ) * angularSample g (h / d) := by
  rw [primitive_slice _ hh]
  apply sum_congr rfl
  intro d hd
  congr 1
  apply sum_congr rfl
  intro a _
  congr 1
  have hdiv : h / d * d = h := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hreal : (↑(h / d) : ℝ) * d = h := by exact_mod_cast hdiv
  have hdpos : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  rw [Nat.cast_mul, ← hreal]
  field_simp

theorem primitive_height_sum (g : ℝ → ℝ) (N : ℕ) :
    (∑ h ∈ Ioc 0 N, (∑ b ∈ Icc 0 h with b.Coprime h, g ((b : ℝ) / h)) / (h : ℝ) ^ 2) =
      ∑ d ∈ Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        ∑ j ∈ Ioc 0 (N / d), angularSample g j / (j : ℝ) ^ 2 := by
  let F : ArithmeticFunction ℝ := ⟨fun d => (μ d : ℝ) / (d : ℝ) ^ 2, by simp⟩
  let G : ArithmeticFunction ℝ := ⟨fun j => angularSample g j / (j : ℝ) ^ 2, by simp⟩
  trans ∑ h ∈ Ioc 0 N, (F * G) h
  · apply sum_congr rfl
    intro h hh
    rw [primitive_slope_inversion _ _ (mem_Ioc.mp hh).1, sum_div,
      ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun d j => F d * G j)]
    apply sum_congr rfl
    intro d hd
    change (μ d : ℝ) * angularSample g (h / d) / (h : ℝ) ^ 2 =
      ((μ d : ℝ) / (d : ℝ) ^ 2) * (angularSample g (h / d) / (↑(h / d) : ℝ) ^ 2)
    have hreal : (↑(h / d) : ℝ) * d = h := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
    rw [← hreal]
    ring
  · exact ArithmeticFunction.sum_Ioc_mul_eq_sum_sum F G N

private theorem partial_basel (N : ℕ) :
    (∑ j ∈ Ioc 0 N, 1 / (j : ℝ) ^ 2) ≤ Real.pi ^ 2 / 6 := by
  rw [← hasSum_zeta_two.tsum_eq]
  exact hasSum_zeta_two.summable.sum_le_tsum _ (fun j _ => by positivity)

theorem primitive_quadrature_error (g : ℝ → ℝ) (N : ℕ) (I C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ j : ℕ, 0 < j → |angularSample g j - (j : ℝ) * I| ≤ C) :
    |(∑ h ∈ Ioc 0 N, (∑ b ∈ Icc 0 h with b.Coprime h, g ((b : ℝ) / h)) / (h : ℝ) ^ 2) -
      ∑ d ∈ Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ 2) *
        ∑ j ∈ Ioc 0 (N / d), I / j| ≤ C * (Real.pi ^ 2 / 6) ^ 2 := by
  have hinner (m : ℕ) :
      |∑ j ∈ Ioc 0 m, (angularSample g j / (j : ℝ) ^ 2 - I / j)| ≤ C * (Real.pi ^ 2 / 6) := by
    calc
      _ ≤ ∑ j ∈ Ioc 0 m, |angularSample g j / (j : ℝ) ^ 2 - I / j| := abs_sum_le_sum_abs ..
      _ ≤ ∑ j ∈ Ioc 0 m, C * (1 / (j : ℝ) ^ 2) := by
        apply sum_le_sum
        intro j hj
        have hj' := (mem_Ioc.mp hj).1
        have hreal : (j : ℝ) ≠ 0 := by positivity
        have he : angularSample g j / (j : ℝ) ^ 2 - I / j =
            (angularSample g j - j * I) / (j : ℝ) ^ 2 := by field_simp
        rw [he, abs_div, abs_of_nonneg (sq_nonneg (j : ℝ)), ← div_eq_mul_one_div]
        exact div_le_div_of_nonneg_right (hquad j hj') (sq_nonneg _)
      _ ≤ C * (Real.pi ^ 2 / 6) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (partial_basel _) hC
  rw [primitive_height_sum, ← sum_sub_distrib]
  simp_rw [← mul_sub, ← sum_sub_distrib]
  calc
    _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ ∑ d ∈ Ioc 0 N, (1 / (d : ℝ) ^ 2) * (C * (Real.pi ^ 2 / 6)) := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
      have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      exact mul_le_mul (div_le_div_of_nonneg_right hmu (sq_nonneg _)) (hinner (N / d))
        (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul]
      calc
        _ ≤ (Real.pi ^ 2 / 6) * (C * (Real.pi ^ 2 / 6)) := by
          gcongr
          exact partial_basel _
        _ = _ := by ring

theorem moebius_basel :
    HasSum (fun n : ℕ => (μ n : ℝ) / (n : ℝ) ^ 2) (6 / Real.pi ^ 2) := by
  have hσ : 1 < (2 : ℂ).re := by norm_num
  have hL := LSeries_one_mul_Lseries_moebius hσ
  rw [LSeries_one_eq_riemannZeta hσ, riemannZeta_two] at hL
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hvalue : LSeries (fun n => (μ n : ℂ)) 2 = 6 / (Real.pi : ℂ) ^ 2 := by
    apply (eq_div_iff (pow_ne_zero 2 hp)).2
    linear_combination 6 * hL
  have hs := (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hσ).LSeriesHasSum
  rw [hvalue] at hs
  apply Complex.hasSum_ofReal.mp
  change HasSum (LSeries.term (fun n => (μ n : ℂ)) 2) _ at hs
  have he : LSeries.term (fun n => (μ n : ℂ)) 2 =
      (fun n : ℕ => (μ n : ℂ) / (n : ℂ) ^ 2) := by
    funext n
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0)]
    norm_cast
  rw [he] at hs
  simpa [push_cast] using hs

theorem harmonic_quotient_error (n d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
    |(harmonic (n / d) : ℝ) - (Real.log n - Real.log d)| ≤ 1 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hd.trans_le hdn
  have hratio : 1 ≤ (n : ℝ) / d := (one_le_div hd').2 (by exact_mod_cast hdn)
  have hfloor : ⌊(n : ℝ) / d⌋₊ = n / d := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
  have hhi := harmonic_floor_le_one_add_log _ hratio
  rw [hfloor, Real.log_div hn'.ne' hd'.ne'] at hhi
  have hlo' := log_le_harmonic_floor _ (zero_le_one.trans hratio)
  rw [hfloor, Real.log_div hn'.ne' hd'.ne'] at hlo'
  rw [abs_le]
  constructor <;> linarith

theorem harmonic_kernel_bound (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    |(harmonic (n / d) : ℝ) - Real.log n| ≤ 1 + Real.log d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hdn : d ≤ n
  · have hb := abs_le.mp (harmonic_quotient_error n d hd hdn)
    rw [abs_le]
    constructor <;> linarith [Real.log_nonneg hd1]
  · have hnd : n < d := lt_of_not_ge hdn
    rw [Nat.div_eq_of_lt hnd, harmonic_zero]
    simp only [Rat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Real.log_nonneg hn1)]
    linarith [Real.log_le_log (by positivity : 0 < (n : ℝ)) (by exact_mod_cast hnd.le : (n : ℝ) ≤ d)]

private theorem summable_log_majorant :
    Summable (fun d : ℕ => (1 + Real.log d) / (d : ℝ) ^ 2) := by
  have hc := LSeriesSummable_logMul_of_lt_re
    (show LSeries.abscissaOfAbsConv 1 < (2 : ℂ).re by
      rw [LSeries.abscissaOfAbsConv_one]
      exact_mod_cast (show (1 : ℝ) < (2 : ℂ).re by norm_num))
  have hr : Summable (fun d : ℕ => Real.log d / (d : ℝ) ^ 2) := by
    apply Complex.summable_ofReal.mp
    apply hc.congr
    intro d
    rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0)]
    simp [LSeries.logMul, Complex.natCast_log, push_cast]
  simpa only [add_div] using hasSum_zeta_two.summable.add hr

noncomputable def harmonicErrorConstant : ℝ :=
  ∑' d : ℕ, (1 + Real.log d) / (d : ℝ) ^ 2

theorem primitive_harmonic_error (n : ℕ) (hn : 0 < n) :
    |(∑ d ∈ Ioc 0 n, ((μ d : ℝ) / (d : ℝ) ^ 2) * (harmonic (n / d) : ℝ)) -
      (6 / Real.pi ^ 2) * Real.log n| ≤ harmonicErrorConstant := by
  let M (d : ℕ) : ℝ := (μ d : ℝ) / (d : ℝ) ^ 2
  let H (d : ℕ) : ℝ := harmonic (n / d)
  have hf : HasSum (fun d => M d * H d) (∑ d ∈ Ioc 0 n, M d * H d) := by
    apply hasSum_sum_of_ne_finset_zero
    intro d hd
    by_cases hz : d = 0
    · simp [M, hz]
    · have hlt : n < d := by
        by_contra! hle
        exact hd (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hz, hle⟩)
      simp [H, Nat.div_eq_of_lt hlt]
  have hconst : HasSum (fun d => M d * Real.log n) ((6 / Real.pi ^ 2) * Real.log n) :=
    moebius_basel.mul_right _
  have herr := hf.sub hconst
  change |(∑ d ∈ Ioc 0 n, M d * H d) - (6 / Real.pi ^ 2) * Real.log n| ≤ _
  rw [← herr.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm herr.summable.norm).trans ?_
  apply herr.summable.norm.tsum_le_tsum _ summable_log_majorant
  intro d
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  by_cases hz : d = 0
  · simp [M, hz]
  · have hm : |M d| ≤ 1 / (d : ℝ) ^ 2 := by
      dsimp only [M]
      rw [abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    calc
      _ ≤ (1 / (d : ℝ) ^ 2) * (1 + Real.log d) :=
        mul_le_mul hm (harmonic_kernel_bound n d hn (Nat.pos_of_ne_zero hz)) (abs_nonneg _)
          (by positivity)
      _ = _ := by ring

theorem primitive_angular_estimate (g : ℝ → ℝ) (N : ℕ) (hN : 0 < N)
    (I C : ℝ) (hC : 0 ≤ C)
    (hquad : ∀ j : ℕ, 0 < j → |angularSample g j - (j : ℝ) * I| ≤ C) :
    |(∑ h ∈ Ioc 0 N, (∑ b ∈ Icc 0 h with b.Coprime h, g ((b : ℝ) / h)) / (h : ℝ) ^ 2) -
        I * ((6 / Real.pi ^ 2) * Real.log N)| ≤
      C * (Real.pi ^ 2 / 6) ^ 2 + |I| * harmonicErrorConstant := by
  have hh (m : ℕ) : (∑ j ∈ Ioc 0 m, I / (j : ℝ)) = I * (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum, div_eq_mul_inv]
    rw [show Icc 1 m = Ioc 0 m from Icc_succ_left_eq_Ioc 0 m]
  have he : (∑ d ∈ Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ 2) *
      ∑ j ∈ Ioc 0 (N / d), I / j) =
        I * ∑ d ∈ Ioc 0 N, ((μ d : ℝ) / (d : ℝ) ^ 2) * (harmonic (N / d) : ℝ) := by
    simp_rw [hh]
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have hq := primitive_quadrature_error g N I C hC hquad
  rw [he] at hq
  apply (abs_sub_le _ _ _).trans
  refine add_le_add hq ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (primitive_harmonic_error N hN) (abs_nonneg I)

end NoThreeInLineWavefront

end

section

namespace NoThreeInLineWavefront

open Finset
open scoped Interval

private theorem monotone_sample_error (g : ℝ → ℝ) (hg : MonotoneOn g (Set.Icc 0 1))
    (j : ℕ) (hj : 0 < j) :
    g 0 ≤ angularSample g j - (j : ℝ) * (∫ x in (0 : ℝ)..1, g x) ∧
    angularSample g j - (j : ℝ) * (∫ x in (0 : ℝ)..1, g x) ≤ g 1 := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  have hd : MonotoneOn (fun x : ℝ => g (x / j)) (Set.Icc (0 : ℝ) (0 + (j : ℝ))) := by
    intro x hx y hy hxy
    apply hg
    · exact ⟨by positivity [hx.1], (div_le_one hj').2 (by simpa using hx.2)⟩
    · exact ⟨by positivity [hy.1], (div_le_one hj').2 (by simpa using hy.2)⟩
    · exact div_le_div_of_nonneg_right hxy hj'.le
  have hleft := hd.sum_le_integral
  have hright := hd.integral_le_sum
  simp only [zero_add, intervalIntegral.integral_comp_div _ hj'.ne', zero_div,
    div_self hj'.ne', smul_eq_mul] at hleft hright
  unfold angularSample
  rw [← Nat.range_succ_eq_Icc_zero]
  constructor
  · rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_div]
    linarith
  · rw [sum_range_succ]
    simp only [div_self hj'.ne']
    linarith

theorem variation_sample_error (g : ℝ → ℝ) (hg : BoundedVariationOn g (Set.Icc 0 1))
    (j : ℕ) (hj : 0 < j) :
    |angularSample g j - (j : ℝ) * (∫ x in (0 : ℝ)..1, g x)| ≤
      |g 0| + variationOnFromTo g (Set.Icc 0 1) 0 1 := by
  obtain ⟨p, q, hp, hq, he, hv⟩ := hg.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  have hvar := hv 0 (by simp) 1 (by simp)
  have hp' := monotone_sample_error p hp j hj
  have hq' := monotone_sample_error q hq j hj
  have hip : IntervalIntegrable p MeasureTheory.volume 0 1 :=
    (show MonotoneOn p (Set.uIcc (0 : ℝ) 1) by simpa [Set.uIcc_of_le] using hp).intervalIntegrable
  have hiq : IntervalIntegrable q MeasureTheory.volume 0 1 :=
    (show MonotoneOn q (Set.uIcc (0 : ℝ) 1) by simpa [Set.uIcc_of_le] using hq).intervalIntegrable
  have hs : angularSample g j = angularSample p j - angularSample q j := by
    simp only [he, angularSample, Pi.sub_apply, sum_sub_distrib]
  have hi : (∫ x in (0 : ℝ)..1, g x) =
      (∫ x in (0 : ℝ)..1, p x) - (∫ x in (0 : ℝ)..1, q x) := by
    rw [he]
    exact intervalIntegral.integral_sub hip hiq
  rw [hs, hi, mul_sub, ← hvar, he, Pi.sub_apply, abs_le]
  have hp01 := hp (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) zero_le_one
  have hq01 := hq (show (0 : ℝ) ∈ Set.Icc 0 1 by simp) (show (1 : ℝ) ∈ Set.Icc 0 1 by simp) zero_le_one
  constructor <;> linarith [le_abs_self (p 0 - q 0), neg_abs_le (p 0 - q 0)]

theorem primitive_angular_bv (g : ℝ → ℝ) (hg : BoundedVariationOn g (Set.Icc 0 1))
    (N : ℕ) (hN : 0 < N) :
    |(∑ h ∈ Ioc 0 N, (∑ b ∈ Icc 0 h with b.Coprime h, g ((b : ℝ) / h)) / (h : ℝ) ^ 2) -
        (∫ x in (0 : ℝ)..1, g x) * ((6 / Real.pi ^ 2) * Real.log N)| ≤
      (|g 0| + variationOnFromTo g (Set.Icc 0 1) 0 1) * (Real.pi ^ 2 / 6) ^ 2 +
        |∫ x in (0 : ℝ)..1, g x| * harmonicErrorConstant := by
  have hC := (abs_nonneg _).trans (variation_sample_error g hg 1 zero_lt_one)
  exact primitive_angular_estimate _ _ hN _ _ hC (variation_sample_error g hg)

end NoThreeInLineWavefront

end

section

namespace NoThreeInLineWavefront

open Finset

private theorem signed_slice_aux (h : ℕ) (f : ℤ → ℝ) :
    (∑ z ∈ Icc (-(h : ℤ)) h, f z) + f 0 =
      (∑ b ∈ Icc 0 h, f b) + ∑ b ∈ Icc 0 h, f (-(b : ℤ)) := by
  let P := (Icc 0 h).image (fun b : ℕ => (b : ℤ))
  let M := (Icc 0 h).image (fun b : ℕ => -(b : ℤ))
  have hP (z : ℤ) : z ∈ P ↔ 0 ≤ z ∧ z ≤ h := by
    simp only [P, mem_image, mem_Icc, Nat.zero_le, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      omega
    · intro hz
      exact ⟨z.toNat, by omega, by omega⟩
  have hM (z : ℤ) : z ∈ M ↔ -(h : ℤ) ≤ z ∧ z ≤ 0 := by
    simp only [M, mem_image, mem_Icc, Nat.zero_le, true_and]
    constructor
    · rintro ⟨b, hb, rfl⟩
      omega
    · intro hz
      exact ⟨(-z).toNat, by omega, by omega⟩
  have hu : P ∪ M = Icc (-(h : ℤ)) h := by
    ext z
    simp only [mem_union, mem_Icc, hP, hM]
    omega
  have hi : P ∩ M = {0} := by
    ext z
    simp only [mem_inter, mem_singleton, hP, hM]
    omega
  have he := sum_union_inter (s₁ := P) (s₂ := M) (f := f)
  rw [hu, hi, sum_singleton] at he
  simpa only [P, M, sum_image (f := f) (by intro a _ b _ hab; exact_mod_cast hab :
    ∀ a ∈ Icc 0 h, ∀ b ∈ Icc 0 h, (a : ℤ) = b → a = b),
    sum_image (f := f) (by intro a _ b _ hab; simpa using hab :
    ∀ a ∈ Icc 0 h, ∀ b ∈ Icc 0 h, -(a : ℤ) = -b → a = b)] using he

noncomputable def halfDirectionSum (g : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ h ∈ Ioc 0 N, (∑ b ∈ Icc 0 h with b.Coprime h, g ((b : ℝ) / h)) / (h : ℝ) ^ 2

noncomputable def signedDirectionSum (g : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∑ h ∈ Ioc 0 N, (∑ z ∈ Icc (-(h : ℤ)) h with z.natAbs.Coprime h,
    g ((z : ℝ) / h)) / (h : ℝ) ^ 2

theorem signed_direction_split (g : ℝ → ℝ) (N : ℕ) (hN : 0 < N) :
    signedDirectionSum g N + g 0 =
      halfDirectionSum g N + halfDirectionSum (fun x => g (-x)) N := by
  have hzero : (∑ h ∈ Ioc 0 N, (if h = 1 then g 0 else 0) / (h : ℝ) ^ 2) = g 0 := by
    rw [sum_eq_single_of_mem 1 (by simpa)]
    · simp
    · intro h _ hne
      simp [hne]
  unfold signedDirectionSum halfDirectionSum
  rw [← hzero, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  rw [← add_div, ← add_div]
  congr 1
  have he := signed_slice_aux h (fun z => if z.natAbs.Coprime h then g ((z : ℝ) / h) else 0)
  simpa [sum_filter, neg_div] using he

noncomputable def halfError (g : ℝ → ℝ) : ℝ :=
  (|g 0| + variationOnFromTo g (Set.Icc 0 1) 0 1) * (Real.pi ^ 2 / 6) ^ 2 +
    |∫ x in (0 : ℝ)..1, g x| * harmonicErrorConstant

theorem signed_angular_bv (g : ℝ → ℝ) (hg : BoundedVariationOn g (Set.Icc (-1) 1))
    (N : ℕ) (hN : 0 < N) :
    |signedDirectionSum g N - (∫ x in (-1 : ℝ)..1, g x) * ((6 / Real.pi ^ 2) * Real.log N)| ≤
      halfError g + halfError (fun x => g (-x)) + |g 0| := by
  have hp : BoundedVariationOn g (Set.Icc 0 1) :=
    hg.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hm : BoundedVariationOn (fun x : ℝ => g (-x)) (Set.Icc 0 1) := by
    apply ne_top_of_le_ne_top hg (eVariationOn.comp_le_of_antitoneOn g (fun x : ℝ => -x)
      (fun x hx y hy hxy => neg_le_neg hxy) ?_)
    rintro x ⟨hx, hx'⟩
    exact ⟨by linarith, by linarith⟩
  have hi : (∫ x in (0 : ℝ)..1, g x) + (∫ x in (0 : ℝ)..1, g (-x)) = ∫ x in (-1 : ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_neg, neg_zero, add_comm]
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply hg.intervalIntegrable
      rw [Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num)
    · apply hg.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl
  have hpos : |halfDirectionSum g N - _| ≤ halfError g := primitive_angular_bv g hp N hN
  have hneg : |halfDirectionSum (fun x => g (-x)) N - _| ≤ halfError (fun x => g (-x)) :=
    primitive_angular_bv _ hm N hN
  have hs := signed_direction_split g N hN
  rw [← hi, add_mul]
  have he : signedDirectionSum g N - ((∫ x in (0 : ℝ)..1, g x) * ((6 / Real.pi ^ 2) * Real.log N) +
      (∫ x in (0 : ℝ)..1, g (-x)) * ((6 / Real.pi ^ 2) * Real.log N)) =
      (halfDirectionSum g N - (∫ x in (0 : ℝ)..1, g x) * ((6 / Real.pi ^ 2) * Real.log N)) +
      (halfDirectionSum (fun x => g (-x)) N -
        (∫ x in (0 : ℝ)..1, g (-x)) * ((6 / Real.pi ^ 2) * Real.log N)) - g 0 := by linarith
  rw [he]
  exact (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add hpos hneg)) le_rfl)

end NoThreeInLineWavefront

end

section

namespace NoThreeInLineWavefront

open Finset

theorem discrete_direction_square_error {α : Type*} (N : ℕ) (hN : 0 < N)
    (directions : ℕ → Finset α) (mass leading : ℕ → α → ℝ)
    (C K E : ℝ) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hcount : ∀ h ∈ Ioc 0 N, ((directions h).card : ℝ) ≤ C * h)
    (hdata : ∀ h ∈ Ioc 0 N, ∀ u ∈ directions h,
      0 ≤ mass h u ∧ 0 ≤ leading h u ∧ leading h u ≤ K ∧
      mass h u ≤ leading h u / h + E / N) :
    (∑ h ∈ Ioc 0 N, ∑ u ∈ directions h, (mass h u) ^ 2) ≤
      (∑ h ∈ Ioc 0 N, ∑ u ∈ directions h, (leading h u / h) ^ 2) + C * (2 * K * E + E ^ 2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let D := 2 * K * E + E ^ 2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlevel (h : ℕ) (hh : h ∈ Ioc 0 N) :
      (∑ u ∈ directions h, (mass h u) ^ 2) ≤
        (∑ u ∈ directions h, (leading h u / h) ^ 2) + C * D / N := by
    have hpos : (0 : ℝ) < h := by exact_mod_cast (mem_Ioc.mp hh).1
    have hle : (h : ℝ) ≤ N := by exact_mod_cast (mem_Ioc.mp hh).2
    have hpoint (u : α) (hu : u ∈ directions h) :
        (mass h u) ^ 2 ≤ (leading h u / h) ^ 2 + D / (N * (h : ℝ)) := by
      obtain ⟨hm, _, hb, ha⟩ := hdata h hh u hu
      calc
        _ ≤ (leading h u / h + E / N) ^ 2 := pow_le_pow_left₀ hm ha _
        _ = (leading h u / h) ^ 2 + (E / N) * (2 * (leading h u / h) + E / N) := by ring
        _ ≤ (leading h u / h) ^ 2 + (E / N) * (2 * (K / h) + E / h) := by
          gcongr
        _ = _ := by dsimp [D]; ring
    calc
      _ ≤ ∑ u ∈ directions h, ((leading h u / h) ^ 2 + D / (N * (h : ℝ))) := sum_le_sum hpoint
      _ = (∑ u ∈ directions h, (leading h u / h) ^ 2) +
            (directions h).card * (D / (N * (h : ℝ))) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      _ ≤ (∑ u ∈ directions h, (leading h u / h) ^ 2) +
            (C * h) * (D / (N * (h : ℝ))) := by
        gcongr
        exact hcount h hh
      _ = _ := by field_simp
  calc
    _ ≤ ∑ h ∈ Ioc 0 N, ((∑ u ∈ directions h, (leading h u / h) ^ 2) + C * D / N) :=
      sum_le_sum hlevel
    _ = _ := by
      rw [sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul]
      dsimp [D]
      field_simp

end NoThreeInLineWavefront

end

section

/-! Shifted lattice sampling of a piecewise constant chord profile, as used
in the discrete-to-integral estimate preceding (11) in Thomas Prellberg,
*A discrete wavefront construction for the no-three-in-line problem*,
arXiv:2612.12629v1. -/

open MeasureTheory Set

namespace Wavefront.Chord

/-- Indices of the lattice t + hℤ in the half-open interval [a,b). -/
noncomputable def indices (a b t h : ℝ) : Finset ℤ :=
  Finset.Ico ⌈(a-t)/h⌉ ⌈(b-t)/h⌉

theorem mem_indices {a b t h : ℝ} (hh : 0 < h) (j : ℤ) :
    j ∈ indices a b t h ↔ t + j*h ∈ Ico a b := by
  rw [indices, Finset.mem_Ico, Int.ceil_le, Int.lt_ceil, div_le_iff₀ hh,
    lt_div_iff₀ hh, Set.mem_Ico]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

/-- The rounding errors at the two ends lie in [0,1), hence the absolute
error in the point count is strictly less than one. -/
theorem count_error {a b t h : ℝ} (hab : a ≤ b) (hh : 0 < h) :
    |((indices a b t h).card : ℝ) - (b-a)/h| < 1 := by
  let x := (a-t)/h
  let y := (b-t)/h
  have hxy : x ≤ y := div_le_div_of_nonneg_right (by linarith) hh.le
  have hcard : ((indices a b t h).card : ℝ) = (⌈y⌉ : ℝ) - ⌈x⌉ := by
    change ((Finset.Ico ⌈x⌉ ⌈y⌉).card : ℝ) = _
    exact_mod_cast Int.card_Ico_of_le ⌈x⌉ ⌈y⌉ (Int.ceil_mono hxy)
  have hlen : (b-a)/h = y-x := by dsimp [x,y]; ring
  rw [hcard, hlen, abs_lt]
  constructor <;> linarith [Int.le_ceil x, Int.le_ceil y, Int.ceil_lt_add_one x,
    Int.ceil_lt_add_one y]

/-- Finite sum of constant pieces; signed heights and overlapping segments
are allowed, with their contributions added on overlaps. -/
noncomputable def profile {ι : Type*} (s : Finset ι) (a b w : ι → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, (Ico (a i) (b i)).indicator (fun _ => w i) x

theorem profile_integral {ι : Type*} (s : Finset ι) (a b w : ι → ℝ)
    (hab : ∀ i ∈ s, a i ≤ b i) :
    (∫ x : ℝ, profile s a b w x) = ∑ i ∈ s, (b i - a i)*w i := by
  unfold profile
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_indicator_const (w i) measurableSet_Ico, Real.volume_real_Ico_of_le (hab i hi),
      smul_eq_mul]
  · intro i _
    exact (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by simp))

/-- The union contains exactly the indices at which a sample can receive
a contribution from one of the selected intervals. -/
noncomputable def sampleIndices {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (t h : ℝ) :
    Finset ℤ := s.biUnion fun i => indices (a i) (b i) t h

theorem profile_samples {ι : Type*} (s : Finset ι) (a b w : ι → ℝ) (t : ℝ) {h : ℝ}
    (hh : 0 < h) :
    (∑ j ∈ sampleIndices s a b t h, profile s a b w (t+j*h)) =
      ∑ i ∈ s, ((indices (a i) (b i) t h).card : ℝ)*w i := by
  classical
  unfold profile
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  let all := sampleIndices s a b t h
  let hits := indices (a i) (b i) t h
  have incl : hits ⊆ all := fun j hj => Finset.mem_biUnion.mpr ⟨i,hi,hj⟩
  calc
    _ = ∑ j ∈ hits, (Ico (a i) (b i)).indicator (fun _ => w i) (t+j*h) := by
      symm
      apply Finset.sum_subset incl
      intro j _ hj
      exact Set.indicator_of_notMem (fun hj' => hj ((mem_indices hh j).mpr hj')) _
    _ = ∑ _j ∈ hits, w i := by
      exact Finset.sum_congr rfl (fun j hj => Set.indicator_of_mem ((mem_indices hh j).mp hj) _)
    _ = _ := by simp [hits]

/-- Discrete sum minus integral divided by the mesh: at most one absolute
height per segment, uniformly in the grid shift and the positive step size. -/
theorem sampling_error {ι : Type*} (s : Finset ι) (a b w : ι → ℝ) (t : ℝ) {h : ℝ}
    (hh : 0 < h) (hab : ∀ i ∈ s, a i ≤ b i) :
    |(∑ j ∈ sampleIndices s a b t h, profile s a b w (t+j*h)) -
      (∫ x : ℝ, profile s a b w x)/h| ≤ ∑ i ∈ s, |w i| := by
  rw [profile_samples _ _ _ _ _ hh, profile_integral _ _ _ _ hab, Finset.sum_div,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
  rw [show ((indices (a i) (b i) t h).card : ℝ)*w i - (b i-a i)*w i/h =
    (((indices (a i) (b i) t h).card : ℝ) - (b i-a i)/h)*w i by ring, abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (count_error (t := t) (hab i hi) hh).le (abs_nonneg (w i))

end Wavefront.Chord

end

section

/-! Uniform variation on an angular slice of the six-by-six field.
For fixed abscissa in the board the distance to the northeast corner
decreases with the ordinate. Thus a cell intersected with the already
swept region occupies an interval along any affine ordinate. -/
namespace Wavefront.Slices
open Finset NoThreeInLineWavefront

noncomputable def indicator (s : Set ℝ) (u : ℝ) : ℝ := s.indicator (fun _ => 1) u

private theorem indicator_le_one (s : Set ℝ) (u : ℝ) :
    0 ≤ indicator s u ∧ indicator s u ≤ 1 := by
  by_cases h : u ∈ s <;> simp [indicator, h]

private theorem indicator_mono (s : Set ℝ) (h : ∀ a ∈ s, ∀ b : ℝ, a ≤ b → b ∈ s) :
    Monotone (indicator s) := by
  intro a b hab
  by_cases ha : a ∈ s
  · simp [indicator, ha, h a ha b hab]
  · simpa [indicator, ha] using (indicator_le_one s b).1

theorem interval_variation (s : Set ℝ)
    (hs : ∀ a ∈ s, ∀ c ∈ s, ∀ b, a ≤ b → b ≤ c → b ∈ s)
    (u : ℕ → ℝ) (hu : Monotone u) (n : ℕ) :
    (∑ i ∈ range n, |indicator s (u (i+1)) - indicator s (u i)|) ≤ 2 := by
  let started : Set ℝ := {x | ∃ a ∈ s, a ≤ x}
  let ended : Set ℝ := started \ s
  have hstart : ∀ a ∈ started, ∀ b : ℝ, a ≤ b → b ∈ started := by
    rintro a ⟨x,hx,hxa⟩ b hab
    exact ⟨x,hx,hxa.trans hab⟩
  have hend : ∀ a ∈ ended, ∀ b : ℝ, a ≤ b → b ∈ ended := by
    rintro a ⟨ha,hna⟩ b hab
    refine ⟨hstart a ha b hab, ?_⟩
    obtain ⟨x,hx,hxa⟩ := ha
    exact fun hb => hna (hs x hx b hb a hxa hab)
  let A (i : ℕ) := indicator started (u i)
  let B (i : ℕ) := indicator ended (u i)
  have hA : Monotone A := (indicator_mono _ hstart).comp hu
  have hB : Monotone B := (indicator_mono _ hend).comp hu
  have he (i : ℕ) : indicator s (u i) = A i - B i := by
    by_cases h : u i ∈ s
    · have h' : u i ∈ started := ⟨_,h,le_rfl⟩
      simp [A,B,indicator,h,h',ended]
    · by_cases h' : u i ∈ started <;> simp [A,B,indicator,h,h',ended]
  calc
    _ ≤ ∑ i ∈ range n, ((A (i+1) - A i) + (B (i+1) - B i)) := by
      apply sum_le_sum
      intro i _
      rw [he, he]
      have ha := hA (Nat.le_succ i)
      have hb := hB (Nat.le_succ i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    _ = (A n - A 0) + (B n - B 0) := by rw [sum_add_distrib, sum_range_sub, sum_range_sub]
    _ ≤ 2 := by
      have ha := (indicator_le_one started (u n)).2
      have hb := (indicator_le_one ended (u n)).2
      have ha0 := (indicator_le_one started (u 0)).1
      have hb0 := (indicator_le_one ended (u 0)).1
      dsimp [A, B]
      linarith

def occupied (x y t lo hi radiusSq : ℝ) : Set ℝ :=
  {u | lo ≤ y+t*u ∧ y+t*u < hi ∧ radiusSq ≤ (1-x)^2 + (1-(y+t*u))^2}

theorem occupied_interval (x y t lo hi r : ℝ) (hhi : hi ≤ 1) :
    ∀ a ∈ occupied x y t lo hi r, ∀ c ∈ occupied x y t lo hi r,
      ∀ b, a ≤ b → b ≤ c → b ∈ occupied x y t lo hi r := by
  rintro a ⟨ha1,ha2,ha3⟩ c ⟨hc1,hc2,hc3⟩ b hab hbc
  rcases le_total 0 t with ht | ht
  · have h1 := mul_le_mul_of_nonneg_left hab ht
    have h2 := mul_le_mul_of_nonneg_left hbc ht
    refine ⟨by linarith, by linarith, ?_⟩
    have hs : (1-(y+t*c))^2 ≤ (1-(y+t*b))^2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonpos_left hab ht
    have h2 := mul_le_mul_of_nonpos_left hbc ht
    refine ⟨by linarith, by linarith, ?_⟩
    have hs : (1-(y+t*a))^2 ≤ (1-(y+t*b))^2 := by
      apply pow_le_pow_left₀ (by linarith) (by linarith)
    linarith

/-- x is the abscissa of the moving point, y+t*u its ordinate. -/
noncomputable def field (x y t r u : ℝ) : ℝ :=
  ∑ i : Fin 6, ∑ j : Fin 6,
    (if (i:ℝ)/6 ≤ x ∧ x < ((i:ℝ)+1)/6 then (pattern i j:ℝ)/10 else 0) *
    indicator (occupied x y t ((j:ℝ)/6) (((j:ℝ)+1)/6) r) u

theorem field_variation (x y t r : ℝ) (u : ℕ → ℝ) (hu : Monotone u) (n : ℕ) :
    (∑ j ∈ range n, |field x y t r (u (j+1)) - field x y t r (u j)|) ≤
      541 / 5 := by
  let W (i j : Fin 6) : ℝ := if (i:ℝ)/6 ≤ x ∧ x < ((i:ℝ)+1)/6 then (pattern i j:ℝ)/10 else 0
  let D (j : Fin 6) (m : ℕ) := indicator (occupied x y t ((j:ℝ)/6) (((j:ℝ)+1)/6) r) (u m)
  have W0 (i j) : 0 ≤ W i j := by dsimp [W]; split_ifs <;> positivity
  have Wle (i j) : W i j ≤ (pattern i j:ℝ)/10 := by
    dsimp [W]
    split_ifs
    · exact le_rfl
    · positivity
  have hD (j : Fin 6) : (∑ m ∈ range n, |D j (m+1)-D j m|) ≤ 2 := by
    apply interval_variation _ (occupied_interval _ _ _ _ _ _ ?_) u hu
    have hj' : (j:ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
    linarith
  have hlocal (m : ℕ) : |field x y t r (u (m+1)) - field x y t r (u m)| ≤
        ∑ i, ∑ j, W i j * |D j (m+1) - D j m| := by
    change |(∑ i, ∑ j, W i j * D j (m+1)) - (∑ i, ∑ j, W i j * D j m)| ≤ _
    simp_rw [← sum_sub_distrib, ← mul_sub]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro i _
    apply (abs_sum_le_sum_abs ..).trans
    simp [abs_mul, abs_of_nonneg (W0 i _)]
  have ht : (∑ i, ∑ j, (pattern i j:ℝ)) = 541 := by exact_mod_cast pattern_total
  calc
    _ ≤ ∑ m ∈ range n, ∑ i, ∑ j, W i j * |D j (m+1) - D j m| := sum_le_sum (fun m _ => hlocal m)
    _ = ∑ i, ∑ j, W i j * ∑ m ∈ range n, |D j (m+1)-D j m| := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ i, ∑ j, ((pattern i j:ℝ)/10)*2 :=
      sum_le_sum (fun i _ => sum_le_sum (fun j _ =>
        mul_le_mul (Wle i j) (hD j) (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)))
    _ = _ := by simp_rw [← sum_mul, ← sum_div]; rw [ht]; norm_num

end Wavefront.Slices

end

section

/-! Total variation under the ray integral in the angular estimate of
Prellberg, arXiv:2612.12629v1, equation (11). -/

open Finset MeasureTheory

namespace NoThreeInLineWavefront

noncomputable def rayIntegral (F : ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ t in (-1 : ℝ)..1, F t u

def partitionVariation (f : ℝ → ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, |f (u (i+1)) - f (u i)|

/-- This pointwise-to-integral estimate applies to each fixed partition. -/
theorem ray_integral_partition (F : ℝ → ℝ → ℝ) (u : ℕ → ℝ) (n : ℕ)
    {C : ℝ} (hi : ∀ i, IntervalIntegrable (fun t => F t (u i)) volume (-1) 1)
    (hv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, partitionVariation (F t) u n ≤ C) :
    partitionVariation (rayIntegral F) u n ≤ 2*C := by
  let d (i : ℕ) (t : ℝ) := |F t (u (i+1)) - F t (u i)|
  have hd (i : ℕ) : IntervalIntegrable (d i) volume (-1) 1 :=
    ((hi (i+1)).sub (hi i)).abs
  have hsum : IntervalIntegrable (fun t => ∑ i ∈ range n, d i t) volume (-1) 1 := by
    rw [show (fun t => ∑ i ∈ range n, d i t) = ∑ i ∈ range n, d i by
      funext t; simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum (range n) (fun i _ => hd i)
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  calc
    partitionVariation (rayIntegral F) u n ≤ ∑ i ∈ range n, ∫ t in (-1 : ℝ)..1, d i t := by
      apply Finset.sum_le_sum
      intro i _
      unfold rayIntegral
      rw [← intervalIntegral.integral_sub (hi (i+1)) (hi i)]
      exact intervalIntegral.abs_integral_le_integral_abs hab
    _ = ∫ t in (-1 : ℝ)..1, ∑ i ∈ range n, d i t :=
      (intervalIntegral.integral_finsetSum (fun i _ => hd i)).symm
    _ ≤ ∫ _t in (-1 : ℝ)..1, C :=
      intervalIntegral.integral_mono_on hab hsum intervalIntegrable_const hv
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring

private theorem evariation_of_partitions {S : Set ℝ} {f : ℝ → ℝ} {D : ℝ}
    (h : ∀ u : ℕ → ℝ, Monotone u → (∀ i, u i ∈ S) → ∀ n, partitionVariation f u n ≤ D) :
    eVariationOn f S ≤ ENNReal.ofReal D := by
  unfold eVariationOn
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h u hu hus n)

/-- Variation on any slope interval (in particular, on [0,1]). -/
theorem ray_integral_evariation {S : Set ℝ} {F : ℝ → ℝ → ℝ} {C : ℝ}
    (hi : ∀ u ∈ S, IntervalIntegrable (fun t => F t u) volume (-1) 1)
    (hv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u : ℕ → ℝ, Monotone u →
      (∀ i, u i ∈ S) → ∀ n, partitionVariation (F t) u n ≤ C) :
    eVariationOn (rayIntegral F) S ≤ ENNReal.ofReal (2*C) := by
  apply evariation_of_partitions
  intro u hu hus n
  exact ray_integral_partition F u n (fun i => hi (u i) (hus i))
    (fun t ht => hv t ht u hu hus n)

/-- A bound K on the magnitude of the ray integral gives a Lipschitz bound
2K for squaring on its range, hence a variation bound 4KC. -/
theorem squared_ray_integral_evariation {S : Set ℝ} {F : ℝ → ℝ → ℝ} {C K : ℝ}
    (hi : ∀ u ∈ S, IntervalIntegrable (fun t => F t u) volume (-1) 1)
    (hv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u : ℕ → ℝ, Monotone u →
      (∀ i, u i ∈ S) → ∀ n, partitionVariation (F t) u n ≤ C)
    (hK : 0 ≤ K) (hm : ∀ x ∈ S, |rayIntegral F x| ≤ K) :
    eVariationOn (fun x => (rayIntegral F x)^2) S ≤ ENNReal.ofReal (4*K*C) := by
  apply evariation_of_partitions
  intro u hu hus n
  let f := rayIntegral F
  have hs := ray_integral_partition F u n (fun i => hi (u i) (hus i))
    (fun t ht => hv t ht u hu hus n)
  have hdiff (i : ℕ) : |f (u (i+1))^2 - f (u i)^2| ≤ 2*K * |f (u (i+1)) - f (u i)| := by
    rw [sq_sub_sq, abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact (abs_add_le ..).trans (by dsimp [f]; linarith [hm _ (hus (i+1)), hm _ (hus i)])
  calc
    _ ≤ ∑ i ∈ range n, (2*K)*|f (u (i+1)) - f (u i)| := Finset.sum_le_sum (fun i _ => hdiff i)
    _ = (2*K) * partitionVariation f u n := (Finset.mul_sum ..).symm
    _ ≤ (2*K) * (2*C) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem ray_integral_and_square_bv {S : Set ℝ} {F : ℝ → ℝ → ℝ} {C K : ℝ}
    (hi : ∀ u ∈ S, IntervalIntegrable (fun t => F t u) volume (-1) 1)
    (hv : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ u : ℕ → ℝ, Monotone u →
      (∀ i, u i ∈ S) → ∀ n, partitionVariation (F t) u n ≤ C)
    (hK : 0 ≤ K) (hm : ∀ x ∈ S, |rayIntegral F x| ≤ K) :
    BoundedVariationOn (rayIntegral F) S ∧ BoundedVariationOn (fun x => (rayIntegral F x)^2) S :=
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ray_integral_evariation hi hv),
   ne_top_of_le_ne_top ENNReal.ofReal_ne_top (squared_ray_integral_evariation hi hv hK hm)⟩

end NoThreeInLineWavefront

end

section

/-! Bounded variation of the squared angular profile of the Prellberg array.
The radius parameter is independent and can be set to the squared distance
of the root to the northeast corner. -/

namespace Wavefront.Slices

open Finset MeasureTheory NoThreeInLineWavefront

private def cellTimes (i j : Fin 6) (x y r u : ℝ) : Set ℝ :=
  {t | ((i:ℝ)/6 ≤ x+t ∧ x+t < ((i:ℝ)+1)/6) ∧
    (j:ℝ)/6 ≤ y+t*u ∧ y+t*u < ((j:ℝ)+1)/6 ∧
    r ≤ (1-(x+t))^2 + (1-(y+t*u))^2}

private theorem cellTimes_measurable (i j : Fin 6) (x y r u : ℝ) :
    MeasurableSet (cellTimes i j x y r u) := by
  have leSet (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {t | f t ≤ g t} := isClosed_le hf hg |>.measurableSet
  have ltSet (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      MeasurableSet {t | f t < g t} := isOpen_lt hf hg |>.measurableSet
  change MeasurableSet (({t : ℝ | (i:ℝ)/6 ≤ x+t} ∩ {t : ℝ | x+t < ((i:ℝ)+1)/6}) ∩
    ({t : ℝ | (j:ℝ)/6 ≤ y+t*u} ∩ ({t : ℝ | y+t*u < ((j:ℝ)+1)/6} ∩
      {t : ℝ | r ≤ (1-(x+t))^2 + (1-(y+t*u))^2})))
  exact ((leSet (fun _ => (i:ℝ)/6) (fun t => x+t) (by fun_prop) (by fun_prop)).inter
      (ltSet (fun t => x+t) (fun _ => ((i:ℝ)+1)/6) (by fun_prop) (by fun_prop))).inter
    ((leSet (fun _ => (j:ℝ)/6) (fun t => y+t*u) (by fun_prop) (by fun_prop)).inter
      ((ltSet (fun t => y+t*u) (fun _ => ((j:ℝ)+1)/6) (by fun_prop) (by fun_prop)).inter
        (leSet (fun _ => r) (fun t => (1-(x+t))^2 + (1-(y+t*u))^2) (by fun_prop) (by fun_prop))))

private theorem field_eq_sum (x y r u t : ℝ) :
    field (x+t) y t r u = ∑ i : Fin 6, ∑ j : Fin 6,
      (cellTimes i j x y r u).indicator (fun _ => (pattern i j : ℝ)/10) t := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : (i:ℝ)/6 ≤ x+t ∧ x+t < ((i:ℝ)+1)/6
  · by_cases hy : u ∈ occupied (x+t) y t ((j:ℝ)/6) (((j:ℝ)+1)/6) r
    · have hmem : t ∈ cellTimes i j x y r u := ⟨hx,hy⟩
      simp [hx, hy, indicator, hmem]
    · have hmem : t ∉ cellTimes i j x y r u := fun h => hy h.2
      simp [hx, hy, indicator, hmem]
  · have hmem : t ∉ cellTimes i j x y r u := fun h => hx h.1
    simp [hx,hmem]

theorem field_interval_integrable (x y r u : ℝ) :
    IntervalIntegrable (fun t => field (x+t) y t r u) volume (-1) 1 := by
  let g (i j : Fin 6) := (cellTimes i j x y r u).indicator (fun _ => (pattern i j : ℝ)/10)
  have hi (i j : Fin 6) : IntervalIntegrable (g i j) volume (-1) 1 := by
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_const (μ := volume) (a := -1) (b := 1)
      (c := (pattern i j:ℝ)/10)).def'.indicator (cellTimes_measurable i j x y r u)
  have heq : (fun t => field (x+t) y t r u) = ∑ i, ∑ j, g i j := by
    funext t
    simpa only [Finset.sum_apply] using field_eq_sum x y r u t
  rw [heq]
  exact IntervalIntegrable.sum univ (fun i _ => IntervalIntegrable.sum univ (fun j _ => hi i j))

theorem field_abs_bound (x y r u t : ℝ) : |field (x+t) y t r u| ≤ 541/10 := by
  have htotal : (∑ i, ∑ j, (pattern i j:ℝ)) = 541 := by exact_mod_cast pattern_total
  rw [field_eq_sum]
  calc
    _ ≤ _ := abs_sum_le_sum_abs ..
    _ ≤ ∑ i : Fin 6, ∑ j : Fin 6, (pattern i j:ℝ)/10 := by
      apply sum_le_sum
      intro i _
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro j _
      by_cases h : t ∈ cellTimes i j x y r u
      · simp [h, abs_of_nonneg (show 0 ≤ (pattern i j : ℝ)/10 by positivity)]
      · simp [h]; positivity
    _ = _ := by simp_rw [← sum_div]; rw [htotal]

noncomputable def profile (x y r : ℝ) : ℝ → ℝ :=
  rayIntegral (fun t u => field (x+t) y t r u)

theorem profile_abs_bound (x y r u : ℝ) : |profile x y r u| ≤ 541/5 := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  calc
    _ ≤ ∫ t in (-1 : ℝ)..1, |field (x+t) y t r u| :=
      intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ _t in (-1 : ℝ)..1, (541/10 : ℝ) :=
      intervalIntegral.integral_mono_on hab (field_interval_integrable x y r u).abs
        intervalIntegrable_const (fun t _ => field_abs_bound x y r u t)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num

/-- Uniform variation bound, valid for every root and every radius-squared cutoff. -/
theorem squared_profile_variation (x y r : ℝ) (S : Set ℝ) :
    eVariationOn (fun u => (profile x y r u)^2) S ≤ ENNReal.ofReal (4*(541/5)^2) := by
  have h := squared_ray_integral_evariation (S := S)
    (F := fun t u => field (x+t) y t r u) (K := 541/5) (C := 541/5)
    (fun u _ => field_interval_integrable x y r u)
    (fun t _ u hu _ n => field_variation (x+t) y t r u hu n)
    (by norm_num) (fun u _ => profile_abs_bound x y r u)
  simpa only [profile, sq, mul_assoc] using h

theorem squared_profile_bv (x y r : ℝ) (S : Set ℝ) :
    BoundedVariationOn (fun u => (profile x y r u)^2) S :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (squared_profile_variation x y r S)

end Wavefront.Slices

end

section

/-!
Geometric estimates for the interval calculation in Section 5 of
Thomas Prellberg, A discrete wavefront construction for the no-three-in-line
problem, arXiv 2612.12629v1.  The bounds below are for arbitrary real boxes
and slopes.  They do not depend on floating point calculations.
-/

namespace Wavefront.Ray

/-- First parameter on the positive ray outside the circle through its origin. -/
noncomputable def entry (x y cx cy m : ℝ) : ℝ :=
  2 * max 0 ((cx - x) + m * (cy - y)) / (1 + m ^ 2)

theorem outside_iff (x y cx cy m t : ℝ) (ht : 0 < t) :
    (x - cx) ^ 2 + (y - cy) ^ 2 ≤
      (x + t - cx) ^ 2 + (y + m * t - cy) ^ 2 ↔
      entry x y cx cy m ≤ t := by
  have hd : 0 < 1 + m ^ 2 := by positivity
  have hfac :
      (x + t - cx) ^ 2 + (y + m * t - cy) ^ 2 -
        ((x - cx) ^ 2 + (y - cy) ^ 2) =
        t * (t * (1 + m ^ 2) - 2 * ((cx - x) + m * (cy - y))) := by ring
  rw [← sub_nonneg, hfac, mul_nonneg_iff_of_pos_left ht]
  unfold entry
  rw [div_le_iff₀ hd]
  by_cases h : 0 ≤ (cx - x) + m * (cy - y)
  · rw [max_eq_right h]
    constructor <;> intro hh <;> linarith
  · rw [max_eq_left (le_of_not_ge h)]
    have hprod := mul_pos ht hd
    constructor <;> intro hh <;> linarith

/-- A lower bound for the entry abscissa throughout one spatial box and
one slope interval. The minimum covers both reflected vertical corners. -/
theorem box_entry_lower (X Y d x y cx cy lo m hi : ℝ)
    (hx : X ≤ x) (hxd : x ≤ X + d) (hyd : y ≤ Y + d)
    (hlo : 0 ≤ lo) (hlm : lo ≤ m) (hmh : m ≤ hi) :
    X + 2 * max 0 ((cx - (X + d)) +
          min (lo * (cy - (Y + d))) (hi * (cy - (Y + d)))) /
          (1 + hi ^ 2) ≤ x + entry x y cx cy m := by
  have hm : 0 ≤ m := le_trans hlo hlm
  have hmin : min (lo * (cy - (Y + d))) (hi * (cy - (Y + d))) ≤
      m * (cy - (Y + d)) := by
    by_cases h : 0 ≤ cy - (Y + d)
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlm h)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hmh (le_of_not_ge h))
  have he : m * (cy - (Y + d)) ≤ m * (cy - y) :=
    mul_le_mul_of_nonneg_left (by linarith) hm
  have hnum := max_le_max_left (0 : ℝ)
    (show (cx - (X + d)) + min (lo * (cy - (Y + d))) (hi * (cy - (Y + d))) ≤
      (cx - x) + m * (cy - y) by linarith)
  have hden : 1 + m ^ 2 ≤ 1 + hi ^ 2 := by
    gcongr
  unfold entry
  apply add_le_add hx
  exact div_le_div₀ (by positivity) (by linarith) (by positivity) hden

/-- Abscissas of horizontal cell-edge crossings, with the entire spatial box
below the edge. For the zero lower slope only the lower bound is needed. -/
theorem crossing_lower (X Y d x y edge m hi : ℝ)
    (hx : X ≤ x) (hy : y ≤ Y + d) (hedge : Y + d ≤ edge)
    (hm : 0 < m) (hmh : m ≤ hi) :
    X + (edge - (Y + d)) / hi ≤ x + (edge - y) / m := by
  apply add_le_add hx
  exact div_le_div₀ (by linarith) (by linarith) hm hmh

theorem crossing_upper (X Y d x y edge lo m : ℝ)
    (hx : x ≤ X + d) (hy : Y ≤ y) (hedge : y ≤ edge)
    (hlo : 0 < lo) (hlm : lo ≤ m) :
    x + (edge - y) / m ≤ X + d + (edge - Y) / lo := by
  apply add_le_add hx
  exact div_le_div₀ (by linarith) (by linarith) hlo hlm

noncomputable def remainingWidth (L R q : ℝ) : ℝ := R - min R (max L q)

/-- Upper contribution of a signed density jump after clipping the boundary
crossing to one vertical strip. -/
theorem jump_upper (L R qlo q qhi jump : ℝ) (hl : qlo ≤ q) (hh : q ≤ qhi) :
    jump * remainingWidth L R q ≤
      if 0 ≤ jump then jump * remainingWidth L R qlo
      else jump * remainingWidth L R qhi := by
  have hmono : Antitone (remainingWidth L R) := by
    intro a b hab
    unfold remainingWidth
    exact sub_le_sub_left (min_le_min_left _ (max_le_max_left _ hab)) _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hmono hl) h
  · exact mul_le_mul_of_nonpos_left (hmono hh) (le_of_not_ge h)

open MeasureTheory Set

/-- In a vertical strip, a jump contributes only to the right of its crossing.
The value at the crossing does not affect the integral. -/
noncomputable def step (q jump u : ℝ) : ℝ :=
  (Ioi q).indicator (fun _ => jump) u

theorem integral_step {L R : ℝ} (hLR : L ≤ R) (q jump : ℝ) :
    (∫ u in L..R, step q jump u) = jump * remainingWidth L R q := by
  have hset : Ioi q ∩ Ioc L R = Ioc (max L q) R := by
    ext u
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc, max_lt_iff]
    tauto
  rw [intervalIntegral.integral_of_le hLR]
  unfold step
  rw [integral_indicator_const _ measurableSet_Ioi, measureReal_restrict_apply measurableSet_Ioi,
    hset, Real.volume_real_Ioc, smul_eq_mul, mul_comm]
  unfold remainingWidth
  by_cases h : max L q ≤ R
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_left (le_of_not_ge h), max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), sub_self]

/-- Pointwise box bounds on the boundary crossings give an upper sum for
the integral, including when some of the cell heights jump downwards. -/
theorem strip_upper {ι : Type*} (I : Finset ι) {L R : ℝ} (hLR : L ≤ R)
    (q lo hi jump : ι → ℝ)
    (hl : ∀ i ∈ I, lo i ≤ q i) (hh : ∀ i ∈ I, q i ≤ hi i) :
    (∫ u in L..R, ∑ i ∈ I, step (q i) (jump i) u) ≤
      ∑ i ∈ I, (if 0 ≤ jump i then jump i * remainingWidth L R (lo i)
        else jump i * remainingWidth L R (hi i)) := by
  have hiInt (i : ι) : IntervalIntegrable (step (q i) (jump i)) volume L R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLR]
    exact (integrableOn_const (μ := volume) (s := Ioc L R) (C := jump i)
      (by simp [Real.volume_Ioc])).integrable.indicator
      measurableSet_Ioi
  rw [intervalIntegral.integral_finsetSum (fun i _ => hiInt i)]
  simp_rw [integral_step hLR]
  exact Finset.sum_le_sum (fun i hi' => jump_upper _ _ _ _ _ _ (hl i hi') (hh i hi'))

end Wavefront.Ray

end

section

/-! Slope-bin integration for §4–5 of Thomas Prellberg, *A discrete wavefront
construction for the no-three-in-line problem*, arXiv:2612.12629v1. -/

open MeasureTheory Set

namespace Wavefront.Angular

/-- An upper sum over a finite increasing partition. No bound is required at
the partition points, and the function need not be continuous. -/
theorem square_integral_partition {N : ℕ} (a : ℕ → ℝ) (ha : Monotone a)
    (f : ℝ → ℝ) (U : ℕ → ℝ)
    (hf : IntervalIntegrable (fun x => f x ^ 2) volume (a 0) (a N))
    (hb : ∀ i < N, ∀ x ∈ Ioo (a i) (a (i+1)), 0 ≤ f x ∧ f x ≤ U i) :
    (∫ x in a 0..a N, f x ^ 2) ≤ ∑ i ∈ Finset.range N, (a (i+1)-a i) * U i ^ 2 := by
  have localInt (i : ℕ) (hi : i < N) :
      IntervalIntegrable (fun x => f x ^ 2) volume (a i) (a (i+1)) := by
    apply hf.mono_set
    rw [uIcc_of_le (ha (Nat.le_succ i)), uIcc_of_le (ha (Nat.zero_le N))]
    exact Icc_subset_Icc (ha (Nat.zero_le i)) (ha hi)
  rw [← intervalIntegral.sum_integral_adjacent_intervals localInt]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hiN := Finset.mem_range.mp hi
  calc
    _ ≤ ∫ _x in a i..a (i+1), U i ^ 2 :=
      intervalIntegral.integral_mono_on_of_le_Ioo (ha (Nat.le_succ i)) (localInt i hiN)
        intervalIntegrable_const (fun x hx =>
          pow_le_pow_left₀ (hb i hiN x hx).1 (hb i hiN x hx).2 2)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]

/-- On N equal bins, each squared bound has coefficient exactly 1/N. -/
theorem square_integral_uniform {N : ℕ} (hn : 0 < N) (f : ℝ → ℝ) (U : ℕ → ℝ)
    (hf : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (hb : ∀ i < N, ∀ x ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N), 0 ≤ f x ∧ f x ≤ U i) :
    (∫ x in (0:ℝ)..1, f x ^ 2) ≤ (∑ i ∈ Finset.range N, U i ^ 2) / N := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let a (i : ℕ) : ℝ := i / N
  have ha : Monotone a := fun _ _ h => div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a N = 1 := by simp [a, hN]
  have part := square_integral_partition (N := N) a ha f U (by simpa only [h0,h1] using hf)
    (by simpa only [a, Nat.cast_add, Nat.cast_one] using hb)
  rw [h0,h1] at part
  apply part.trans_eq
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [a, Nat.cast_add, Nat.cast_one]
  ring

/-- The two axes and the two signs give four nonnegative-slope integrals. -/
def signedSlope (negative : Bool) (x : ℝ) : ℝ := if negative then -x else x

noncomputable def angularEnergy (f : Fin 2 → ℝ → ℝ) : ℝ :=
  ∫ u in (-1:ℝ)..1, (f 0 u)^2 + (f 1 u)^2

/-- Upper bound on J(p) using four families of slope-bin bounds. The index
`axis` denotes (1,u) or (u,1); the boolean selects a sign of u. -/
theorem energy_le_bins {N : ℕ} (hn : 0 < N) (f : Fin 2 → ℝ → ℝ)
    (U : Fin 2 → Bool → ℕ → ℝ)
    (hf : ∀ axis, IntervalIntegrable (fun u => (f axis u)^2) volume (-1) 1)
    (hb : ∀ axis neg i, i < N → ∀ u ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N),
      0 ≤ f axis (signedSlope neg u) ∧ f axis (signedSlope neg u) ≤ U axis neg i) :
    angularEnergy f ≤ (∑ axis, ∑ neg, ∑ i ∈ Finset.range N, (U axis neg i)^2) / N := by
  have leftInt (axis) : IntervalIntegrable (fun u => (f axis u)^2) volume (-1) 0 :=
    (hf axis).mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                           exact Icc_subset_Icc le_rfl (by norm_num))
  have rightInt (axis) : IntervalIntegrable (fun u => (f axis u)^2) volume 0 1 :=
    (hf axis).mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                           exact Icc_subset_Icc (by norm_num) le_rfl)
  have signedInt (axis neg) :
      IntervalIntegrable (fun u => (f axis (signedSlope neg u))^2) volume 0 1 := by
    cases neg with
    | false => exact rightInt axis
    | true =>
      have h := (IntervalIntegrable.iff_comp_neg (f := fun u => (f axis u)^2)).mp
        (leftInt axis).symm
      simpa [signedSlope] using h
  have split (axis) : (∫ u in (-1:ℝ)..1, (f axis u)^2) =
      ∑ neg : Bool, ∫ u in (0:ℝ)..1, (f axis (signedSlope neg u))^2 := by
    rw [Fintype.sum_bool]
    simp only [signedSlope, Bool.false_eq_true, ite_false, ite_true]
    have negInt := intervalIntegral.integral_comp_neg (a := 0) (b := 1)
      (f := fun u => (f axis u)^2)
    simp only [neg_zero] at negInt
    rw [negInt, intervalIntegral.integral_add_adjacent_intervals (leftInt axis) (rightInt axis)]
  calc
    angularEnergy f = ∑ axis : Fin 2, ∑ neg : Bool,
        ∫ u in (0:ℝ)..1, (f axis (signedSlope neg u))^2 := by
      rw [angularEnergy, intervalIntegral.integral_add (hf 0) (hf 1), Fin.sum_univ_two,
        ← split, ← split]
    _ ≤ ∑ axis : Fin 2, ∑ neg : Bool, (∑ i ∈ Finset.range N, (U axis neg i)^2) / N :=
      Finset.sum_le_sum fun axis _ => Finset.sum_le_sum fun neg _ =>
        square_integral_uniform hn _ _ (signedInt axis neg) (hb axis neg)
    _ = _ := by simp only [Finset.sum_div]

/-- Integer normalization used by the paper's box calculation. If the bin
numerators are certified in units of 1/(10 M) and their squares sum to at most
N times the recorded peak, then J(p) is bounded by the reported fraction. -/
theorem energy_le_integer_certificate {N M : ℕ} (hn : 0 < N) (hm : 0 < M)
    (f : Fin 2 → ℝ → ℝ) (z : Fin 2 → Bool → ℕ → ℕ) (peak : ℕ)
    (hf : ∀ axis, IntervalIntegrable (fun u => (f axis u)^2) volume (-1) 1)
    (hb : ∀ axis neg i, i < N → ∀ u ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N),
      0 ≤ f axis (signedSlope neg u) ∧ f axis (signedSlope neg u) ≤ z axis neg i / (10*M : ℝ))
    (hpeak : (∑ axis, ∑ neg, ∑ i ∈ Finset.range N, (z axis neg i)^2) ≤ N * peak) :
    angularEnergy f ≤ (peak : ℝ) / (100 * M^2) := by
  let V := ∑ axis, ∑ neg, ∑ i ∈ Finset.range N, (z axis neg i)^2
  have hr : (V : ℝ) ≤ N * (peak : ℝ) := by exact_mod_cast hpeak
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  calc
    angularEnergy f ≤ (∑ axis, ∑ neg, ∑ i ∈ Finset.range N,
        ((z axis neg i : ℝ)/(10*(M : ℝ)))^2) / (N : ℝ) :=
      energy_le_bins hn f _ hf hb
    _ = (V : ℝ) / (10*(M : ℝ))^2 / (N : ℝ) := by
      simp only [V, Nat.cast_sum, Nat.cast_pow, div_pow, ← Finset.sum_div]
    _ ≤ ((N : ℝ) * peak) / (10*(M : ℝ))^2 / (N : ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr (by positivity)) (by positivity)
    _ = (peak : ℝ) / (100 * M^2) := by field_simp; ring

end Wavefront.Angular

end

section

/-! Weighted trials in the proof of Lemma 3 of Thomas Prellberg,
A discrete wavefront construction for the no-three-in-line problem (2026).
-/
namespace Wavefront.Sweep

noncomputable def factor (p a X : ℝ) : ℝ := (1 - a * X) / (1 - a * p)

private theorem denom_pos {p a : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (ha : a ≤ 1) :
    0 < 1 - a * p := by
  have h := mul_le_mul_of_nonneg_right ha hp
  linarith

theorem mean_factor {p a : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (ha : a ≤ 1) :
    (1 - p) * factor p a 0 + p * factor p a 1 = 1 := by
  have hd := (denom_pos hp hp' ha).ne'
  unfold factor
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]
  ring

private theorem factor_bound {p a X : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hX : 0 ≤ X) (hX' : X ≤ 1) :
    0 ≤ factor p a X ∧ factor p a X ≤ Real.exp (2*p) := by
  have hd := denom_pos hp (by linarith) ha'
  have hn : a * X ≤ 1 := (mul_le_mul_of_nonneg_left hX' ha).trans (by simpa using ha')
  constructor
  · exact div_nonneg (by linarith) hd.le
  · calc
      factor p a X ≤ 1 / (1 - p) := by
        apply div_le_div₀ (by norm_num) (by nlinarith [mul_nonneg ha hX]) (by linarith)
        have h := mul_le_mul_of_nonneg_right ha' hp
        linarith
      _ ≤ 1 + 2*p := by
        apply (div_le_iff₀ (by linarith : 0 < 1 - p)).2
        nlinarith [mul_nonneg hp (show 0 ≤ 1-2*p by linarith)]
      _ ≤ Real.exp (2*p) := by linarith [Real.add_one_le_exp (2*p)]

/-- Inactive multipliers may be discarded, so b counts only the later
sites with a nontrivial multiplier in this trial. -/
theorem shared_trial {b : ℕ} (a : Fin b → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    (1 - p) * (∏ i, factor p (a i) 0) + p * (∏ i, factor p (a i) 1) ≤
      Real.exp (4 * p * (b.choose 2 : ℝ)) := by
  match b with
  | 0 => simp
  | 1 =>
    simp [mean_factor hp (by linarith : p < 1) (ha 0).2]
  | b + 2 =>
    have hprod (X : ℝ) (hX : 0 ≤ X) (hX' : X ≤ 1) :
        (∏ i, factor p (a i) X) ≤ Real.exp (2*p*((b+2:ℕ):ℝ)) := by
      rw [mul_comm (2*p), Real.exp_nat_mul]
      calc
        _ ≤ ∏ _i : Fin (b+2), Real.exp (2*p) := by
          apply Finset.prod_le_prod₀
          · exact fun i _ => (factor_bound hp hp' (ha i).1 (ha i).2 hX hX').1
          · exact fun i _ => (factor_bound hp hp' (ha i).1 (ha i).2 hX hX').2
        _ = _ := by simp
    have h0 := mul_le_mul_of_nonneg_left (hprod 0 le_rfl (by norm_num))
      (show 0 ≤ 1-p by linarith)
    have h1 := mul_le_mul_of_nonneg_left (hprod 1 (by norm_num) le_rfl) hp
    have hchoose : b + 2 ≤ 2 * (b+2).choose 2 := by
      rw [Nat.choose_two_right]
      have h := Nat.even_mul_pred_self (b+2)
      have he : 2 ∣ (b+2)*((b+2)-1) := even_iff_two_dvd.mp h
      rw [Nat.mul_div_cancel' he]
      exact Nat.le_mul_of_pos_right (b+2) (show 0 < b+2-1 by omega)
    have hc : ((b+2:ℕ):ℝ) ≤ 2*((b+2).choose 2:ℝ) := by exact_mod_cast hchoose
    calc
      _ ≤ Real.exp (2*p*((b+2:ℕ):ℝ)) := by nlinarith only [h0,h1]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hc hp])

/-- Each child records the next trial in its own history. Branches may
terminate at different depths when the sweep is cancelled or a weight freezes. -/
inductive TrialTree where
  | done
  | trial (p : ℝ) (b : ℕ) (a : Fin b → ℝ) (failure success : TrialTree)

namespace TrialTree

noncomputable def meanProduct : TrialTree → ℝ
  | .done => 1
  | .trial p _ a l r =>
      (1-p) * (∏ i, factor p (a i) 0) * meanProduct l +
      p * (∏ i, factor p (a i) 1) * meanProduct r

noncomputable def budget : TrialTree → ℝ
  | .done => 0
  | .trial p b _ l r => 4*p*(b.choose 2:ℝ) + max (budget l) (budget r)

def admissible : TrialTree → Prop
  | .done => True
  | .trial p _ a l r =>
      0 ≤ p ∧ p ≤ 1/2 ∧ (∀ i, 0 ≤ a i ∧ a i ≤ 1) ∧ admissible l ∧ admissible r

theorem meanProduct_le (t : TrialTree) (ht : admissible t) :
    meanProduct t ≤ Real.exp (budget t) := by
  induction t with
  | done => simp [meanProduct, budget]
  | trial p b a l r ihl ihr =>
    obtain ⟨hp, hp', ha, hl, hr⟩ := ht
    let M := max (budget l) (budget r)
    have hL : meanProduct l ≤ Real.exp M := (ihl hl).trans
      (Real.exp_le_exp.mpr (le_max_left _ _))
    have hR : meanProduct r ≤ Real.exp M := (ihr hr).trans
      (Real.exp_le_exp.mpr (le_max_right _ _))
    have wL : 0 ≤ (1-p) * ∏ i, factor p (a i) 0 := by
      apply mul_nonneg (by linarith)
      exact Finset.prod_nonneg (fun i _ => (factor_bound hp hp' (ha i).1 (ha i).2
        le_rfl (by norm_num)).1)
    have wR : 0 ≤ p * ∏ i, factor p (a i) 1 := by
      apply mul_nonneg hp
      exact Finset.prod_nonneg (fun i _ => (factor_bound hp hp' (ha i).1 (ha i).2
        (by norm_num) le_rfl).1)
    unfold meanProduct budget
    rw [Real.exp_add]
    calc
      _ ≤ ((1-p) * (∏ i, factor p (a i) 0) + p * (∏ i, factor p (a i) 1)) *
          Real.exp M := by
            rw [add_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hL wL) (mul_le_mul_of_nonneg_left hR wR)
      _ ≤ _ := mul_le_mul_of_nonneg_right (shared_trial a hp hp' ha) (Real.exp_pos M).le

end TrialTree
end Wavefront.Sweep

end

section

/-! Finite-tree version of the stopped weight estimate (4) in Thomas Prellberg,
*A discrete wavefront construction for the no-three-in-line problem*,
arXiv:2612.12629v1. Each terminal outcome records its path probability and
its final weight; equal-weight leaves on different paths are counted separately. -/

namespace Wavefront.Sweep.StoppedWeight

structure Trial where
  p : ℝ
  a : ℝ
  prob_nonneg : 0 ≤ p
  prob_le : p ≤ 1 / 2
  coeff_nonneg : 0 ≤ a
  coeff_le : a ≤ 1

inductive Tree where
  | stop
  | branch (trial : Trial) (failure success : Tree)

def reweight (q : ℝ) (leaves : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  leaves.map fun l => (q * l.1, l.2)

/-- A branch may stop at any history. At or above K it stops automatically.
In particular, no multiplier is ever applied after the threshold is reached. -/
noncomputable def outcomes (K : ℝ) : Tree → ℝ → List (ℝ × ℝ)
  | .stop, w => [(1,w)]
  | .branch t l r, w =>
      if K ≤ w then [(1,w)] else
        reweight (1 - t.p) (outcomes K l (w * factor t.p t.a 0)) ++
        reweight t.p (outcomes K r (w * factor t.p t.a 1))

noncomputable def expectation (leaves : List (ℝ × ℝ)) (g : ℝ → ℝ) : ℝ :=
  (leaves.map fun l => l.1 * g l.2).sum

private theorem expectation_reweight (q : ℝ) (leaves : List (ℝ × ℝ)) (g : ℝ → ℝ) :
    expectation (reweight q leaves) g = q * expectation leaves g := by
  induction leaves with
  | nil => simp [expectation, reweight]
  | cons l ls ih =>
    change (q*l.1)*g l.2 + expectation (reweight q ls) g =
      q * (l.1*g l.2 + expectation ls g)
    rw [ih]
    ring

private theorem expectation_append (l r : List (ℝ × ℝ)) (g : ℝ → ℝ) :
    expectation (l ++ r) g = expectation l g + expectation r g := by
  simp [expectation]

/-- Both probability normalization and the stopped mean follow by taking
the terminal expectation of an affine function. -/
theorem affine_mean (K : ℝ) (t : Tree) (w c b : ℝ) :
    expectation (outcomes K t w) (fun z => c*z+b) = c*w+b := by
  induction t generalizing w with
  | stop => simp [outcomes, expectation]
  | branch t l r ihl ihr =>
    by_cases h : K ≤ w
    · simp [outcomes, h, expectation]
    · rw [outcomes, ite_eq_right h, expectation_append, expectation_reweight, expectation_reweight,
        ihl, ihr]
      have hav := mean_factor t.prob_nonneg (by linarith [t.prob_le] : t.p < 1) t.coeff_le
      calc
        _ = c*w * ((1-t.p)*factor t.p t.a 0 + t.p*factor t.p t.a 1) + b := by ring
        _ = c*w+b := by rw [hav]; ring

private theorem multiplier_bounds (t : Trial) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    0 ≤ factor t.p t.a x ∧ factor t.p t.a x ≤ 2 := by
  have hax : t.a*x ≤ 1 := (mul_le_mul_of_nonneg_left hx' t.coeff_nonneg).trans
    (by simpa using t.coeff_le)
  have hap : t.a*t.p ≤ 1/2 := (mul_le_mul_of_nonneg_right t.coeff_le t.prob_nonneg).trans
    (by simpa using t.prob_le)
  have hd : 0 < 1-t.a*t.p := by linarith
  unfold factor
  exact ⟨div_nonneg (by linarith) hd.le,
    (div_le_iff₀ hd).mpr (by linarith [mul_nonneg t.coeff_nonneg hx])⟩

/-- The bound extends to every path, including any branch of probability zero. -/
theorem outcome_bounds (K : ℝ) (t : Tree) (w : ℝ) (hw : 0 ≤ w ∧ w ≤ 2*K) :
    ∀ l ∈ outcomes K t w, 0 ≤ l.1 ∧ 0 ≤ l.2 ∧ l.2 ≤ 2*K := by
  induction t generalizing w with
  | stop => simpa [outcomes] using hw
  | branch q l r ihl ihr =>
    by_cases h : K ≤ w
    · simpa [outcomes, h] using hw
    · have child (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
          0 ≤ w * factor q.p q.a x ∧ w * factor q.p q.a x ≤ 2*K := by
        have hf := multiplier_bounds q hx hx'
        exact ⟨mul_nonneg hw.1 hf.1,
          (mul_le_mul_of_nonneg_left hf.2 hw.1).trans (by linarith)⟩
      intro leaf hleaf
      rw [outcomes, ite_eq_right h, List.mem_append] at hleaf
      rcases hleaf with hfail | hsucc
      · rcases List.mem_map.mp hfail with ⟨source, hsource, rfl⟩
        obtain ⟨hp, hw'⟩ := ihl _ (child 0 (by norm_num) (by norm_num)) source hsource
        exact ⟨mul_nonneg (by linarith [q.prob_le]) hp, hw'⟩
      · rcases List.mem_map.mp hsucc with ⟨source, hsource, rfl⟩
        obtain ⟨hp, hw'⟩ := ihr _ (child 1 (by norm_num) (by norm_num)) source hsource
        exact ⟨mul_nonneg q.prob_nonneg hp, hw'⟩

/-- Equation (4) from initial weight one: total probability one, expected
terminal weight one, and final weights in [0,2K] on every terminal path. -/
theorem stopped_estimate {K : ℝ} (hK : 1 ≤ K) (t : Tree) :
    expectation (outcomes K t 1) (fun _ => 1) = 1 ∧
    expectation (outcomes K t 1) (fun z => z) = 1 ∧
    ∀ l ∈ outcomes K t 1, 0 ≤ l.1 ∧ 0 ≤ l.2 ∧ l.2 ≤ 2*K := by
  refine ⟨?_, ?_, outcome_bounds K t 1 ⟨by norm_num, by linarith⟩⟩
  · simpa using affine_mean K t 1 0 1
  · simpa only [one_mul, add_zero] using affine_mean K t 1 1 0

end Wavefront.Sweep.StoppedWeight

end

section

/-! Weighted Markov and the high-moment limit used after (8) and (9) in
Thomas Prellberg, A discrete wavefront construction for the no-three-in-line
problem, arXiv:2612.12629v1. -/

open Filter MeasureTheory Topology

namespace Wavefront.Retirement

private theorem exists_small_positive_power {r e : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (he : 0 < e) : ∃ k : ℕ, 0 < k ∧ r^k < e := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  exact ((eventually_gt_atTop 0).and (h.eventually_lt_const he)).exists

/-- A geometrically decaying family of bounds on the same limsup forces
an eventually nonnegative bounded-above quantity to converge to zero. -/
theorem tendsto_zero_of_power_limsup {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hf : ∀ᶠ i in l, 0 ≤ f i)
    (hb : l.IsBoundedUnder (· ≤ ·) f) (hm : ∀ k : ℕ, 0 < k → limsup f l ≤ r^k) :
    Tendsto f l (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hf] with i hi using ha.trans_le hi
  · intro e he
    obtain ⟨k,hk,hpow⟩ := exists_small_positive_power hr hr' he
    exact eventually_lt_of_limsup_lt ((hm k hk).trans_lt hpow) hb

/-- On an event where the observable exceeds `c`, its weighted kth moment
dominates the event's weighted mass multiplied by `c^k`. -/
theorem weighted_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Set Ω} (hA : MeasurableSet A) {Z X : Ω → ℝ} (hZ : ∀ w, 0 ≤ Z w)
    (hX : ∀ w, 0 ≤ X w) (hZi : Integrable Z μ) (k : ℕ)
    (hM : Integrable (fun w => Z w * (X w)^k) μ) {c : ℝ} (hc : 0 ≤ c)
    (hbad : ∀ w ∈ A, c ≤ X w) :
    (∫ w, A.indicator Z w ∂μ) * c^k ≤ ∫ w, Z w * (X w)^k ∂μ := by
  rw [← integral_mul_const]
  apply integral_mono ((hZi.indicator hA).mul_const _) hM
  intro w
  change A.indicator Z w * c^k ≤ Z w * X w ^ k
  by_cases hw : w ∈ A
  · rw [Set.indicator_of_mem hw]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc (hbad w hw) k) (hZ w)
  · rw [Set.indicator_of_notMem hw, zero_mul]
    exact mul_nonneg (hZ w) (pow_nonneg (hX w) k)

/-- The threshold and the moments are already divided by the common scale
(logarithm of the side in the application). The index-dependent type `V i`
allows every board to have its own finite collection of sites. The hypotheses
need uniformity over sites for each fixed exponent only. -/
theorem uniform_weighted_loss_of_moments
    {ι : Type*} {l : Filter ι} {V : ι → Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : (i : ι) → Measure (Ω i))
    (A : (i : ι) → V i → Set (Ω i)) (Z X : (i : ι) → V i → Ω i → ℝ)
    (hA : ∀ i v, MeasurableSet (A i v))
    (hZ : ∀ i v w, 0 ≤ Z i v w) (hX : ∀ i v w, 0 ≤ X i v w)
    (hZi : ∀ i v, Integrable (Z i v) (μ i))
    (hMi : ∀ i v (k : ℕ), 0 < k →
      Integrable (fun w => Z i v w * (X i v w)^k) (μ i))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {threshold : ι → ℝ} (ht : Tendsto threshold l (𝓝 b))
    (hbad : ∀ᶠ i in l, ∀ v w, w ∈ A i v → threshold i ≤ X i v w)
    (hm : ∀ (k : ℕ), 0 < k → ∀ d : ℝ, 0 < d → ∀ᶠ i in l,
      ∀ v, (∫ w, Z i v w * (X i v w)^k ∂(μ i)) ≤ a^k + d) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in l, ∀ v,
      |∫ w, (A i v).indicator (Z i v) w ∂(μ i)| < e := by
  intro e he
  let c := (a+b)/2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc : 0 < c := ha.trans_lt hac
  obtain ⟨k,hk,hpow⟩ := exists_small_positive_power (div_nonneg ha hc.le)
    ((div_lt_one hc).2 hac) he
  rw [div_pow] at hpow
  have hck := pow_pos hc k
  have hgap := (div_lt_iff₀ hck).1 hpow
  let d := (e*c^k - a^k)/2
  have hd : 0 < d := by dsimp [d]; linarith
  filter_upwards [ht.eventually_const_lt hcb, hbad, hm k hk d hd] with i hi hret hmoment
  intro v
  have hW := weighted_markov (μ := μ i) (hA i v) (hZ i v) (hX i v)
    (hZi i v) k (hMi i v k hk) hc.le (fun w hw => hi.le.trans (hret v w hw))
  rw [abs_of_nonneg (integral_nonneg (Set.indicator_nonneg (fun w _ => hZ i v w)))]
  by_contra! hle
  have hge := mul_le_mul_of_nonneg_right hle hck.le
  have hM := hmoment v
  dsimp [d] at hM
  linarith

/-- The same result in the unnormalized units of (8) and (9). The common
scale may be zero on small boards and must become strictly positive. -/
theorem uniform_raw_moment_retirement
    {ι : Type*} {l : Filter ι} {V : ι → Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ : (i : ι) → Measure (Ω i))
    (A : (i : ι) → V i → Set (Ω i)) (Z I : (i : ι) → V i → Ω i → ℝ)
    (hA : ∀ i v, MeasurableSet (A i v))
    (hZ : ∀ i v w, 0 ≤ Z i v w) (hI : ∀ i v w, 0 ≤ I i v w)
    (hZi : ∀ i v, Integrable (Z i v) (μ i))
    (hMi : ∀ i v (k : ℕ), 0 < k →
      Integrable (fun w => Z i v w * (I i v w)^k) (μ i))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    {threshold L : ι → ℝ} (ht : Tendsto threshold l (𝓝 b))
    (hL : ∀ i, 0 ≤ L i) (hp : ∀ᶠ i in l, 0 < L i)
    (hbad : ∀ᶠ i in l, ∀ v w, w ∈ A i v → threshold i * L i ≤ I i v w)
    (hm : ∀ k : ℕ, 0 < k → ∀ d : ℝ, 0 < d → ∀ᶠ i in l, ∀ v,
      (∫ w, Z i v w * (I i v w)^k ∂(μ i)) ≤ (a * L i)^k + d*(L i)^k) :
    ∀ e : ℝ, 0 < e → ∀ᶠ i in l, ∀ v,
      |∫ w, (A i v).indicator (Z i v) w ∂(μ i)| < e := by
  refine uniform_weighted_loss_of_moments μ A Z (fun i v w => I i v w / L i)
    hA hZ (fun i v w => div_nonneg (hI i v w) (hL i)) hZi ?_ ha hab ht ?_ ?_
  · intro i v k hk
    simpa only [div_pow, ← mul_div_assoc] using (hMi i v k hk).div_const ((L i)^k)
  · filter_upwards [hbad, hp] with i hi hiL
    exact fun v w hw => (le_div_iff₀ hiL).2 (hi v w hw)
  · intro k hk d hd
    filter_upwards [hm k hk d hd, hp] with i hi hiL
    intro v
    simp only [div_pow, ← mul_div_assoc, integral_div]
    apply (div_le_iff₀ (pow_pos hiL k)).2
    simpa only [mul_pow, add_mul] using hi v

end Wavefront.Retirement

end

section

namespace Wavefront
open NoThreeInLineWavefront Filter
open scoped Topology

def Legal (n : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (∀ z ∈ S, z.1 < n ∧ z.2 < n) ∧
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
    ((b.1 : ℤ) - a.1) * ((c.2 : ℤ) - a.2) ≠ ((b.2 : ℤ) - a.2) * ((c.1 : ℤ) - a.1))

/-- A finite law on actual grid configurations, with legality checked on its support. -/
structure BoardLaw (n : ℕ) where
  support : Finset (Finset (ℕ × ℕ))
  prob : Finset (ℕ × ℕ) → ℝ
  nonneg : ∀ S ∈ support, 0 ≤ prob S
  normalized : ∑ S ∈ support, prob S = 1
  legal : ∀ S ∈ support, Legal n S

noncomputable def BoardLaw.mean {n : ℕ} (L : BoardLaw n) : ℝ :=
  ∑ S ∈ L.support, L.prob S * (S.card : ℝ)

theorem BoardLaw.witness {n : ℕ} (L : BoardLaw n) {t : ℝ} (ht : t < L.mean) :
    ∃ S, Legal n S ∧ t < S.card := by
  by_contra! h
  have hbound : L.mean ≤ ∑ S ∈ L.support, L.prob S * t := by
    apply Finset.sum_le_sum
    intro S hS
    exact mul_le_mul_of_nonneg_left (h S (L.legal S hS)) (L.nonneg S hS)
  rw [← Finset.sum_mul, L.normalized, one_mul] at hbound
  exact ht.not_ge hbound

/-- Final step on the subsequence n = 6k.  The stochastic estimate that still
needs to be supplied is the normalized loss bound in hmean and hlim. -/
theorem densityGain_of_loss (law : (k : ℕ) → BoardLaw (6*k)) (loss : ℕ → ℝ)
    (hlim : Tendsto loss atTop (𝓝 0))
    (hmean : ∀ᶠ k in atTop,
      (∑ i, ∑ j, siteMass scale k i j) - loss k * (6*(k:ℝ)) ≤ (law k).mean) :
    ∃ d : ℝ, 0 < d ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ∃ S : Finset (ℕ × ℕ),
      Legal n S ∧ (3/2+d)*(n:ℝ) ≤ S.card := by
  refine ⟨1/200, by norm_num, ?_⟩
  have hsmall : ∀ᶠ k in atTop, loss k < (1/100000 : ℝ) :=
    hlim.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hsmall.and hmean)
  intro B
  let k := max B K + 1
  have hk : 0 < k := Nat.zero_lt_succ _
  have hkK : K ≤ k := by dsimp [k]; omega
  have hkB : B < 6*k := by dsimp [k]; omega
  obtain ⟨hε, hμ⟩ := hK k hkK
  have hk' : (0 : ℝ) < 6*(k:ℝ) := by positivity
  have hmargin := mass_margin k hk
  have hremainder := mul_lt_mul_of_pos_right hε hk'
  have hex : (3/2 + 1/200 : ℝ) * (6*(k:ℝ)) < (law k).mean := by
    linarith
  obtain ⟨S, hS, hcard⟩ := (law k).witness hex
  exact ⟨6*k, hkB, S, hS, by exact_mod_cast hcard.le⟩

end Wavefront

end
