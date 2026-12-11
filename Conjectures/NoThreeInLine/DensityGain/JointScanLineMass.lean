import Conjectures.NoThreeInLine.DensityGain.JointScanLineAccounting
import Conjectures.NoThreeInLine.DensityGain.JointScanLineSpending
import Conjectures.NoThreeInLine.DensityGain.SweepLimit

namespace Wavefront.JointScan.Paper

open Finset
open scoped Classical

private def dx (v w : Point) := ((v.1:ℤ)-w.1).natAbs
private def dy (v w : Point) := ((v.2:ℤ)-w.2).natAbs

theorem height_positive {v w : Point} (hn : v ≠ w) : 0 < lineHeight v w := by
  have h : 0 < dx v w ∨ 0 < dy v w := by
    by_contra! h
    exact hn (Prod.ext (by dsimp [dx] at h;omega) (by dsimp [dy] at h;omega))
  apply Nat.div_pos
  · rcases h with hx|hy
    · exact (Nat.gcd_le_left _ hx).trans (le_max_left ..)
    · exact (Nat.gcd_le_right _ hy).trans (le_max_right ..)
  · exact Nat.gcd_pos_iff.mpr h

private def proj (v w a : Point) : ℕ := if dy v w ≤ dx v w then a.1 else a.2

private theorem projected_separation {v w a b : Point} (hn : v ≠ w) (hab : a ≠ b)
    (ha : col v w a) (hb : col v w b) :
    lineHeight v w ≤ ((proj v w a : ℤ)-proj v w b).natAbs := by
  have hdet : ((v.1:ℤ)-w.1)*((a.2:ℤ)-b.2) = ((v.2:ℤ)-w.2)*((a.1:ℤ)-b.1) := by
    unfold col at ha hb
    linear_combination hb-ha
  have hdetN : dx v w * dy a b = dy v w * dx a b := by
    simpa only [dx,dy,Int.natAbs_mul] using congrArg Int.natAbs hdet
  have hpos : 0 < dx v w ∨ 0 < dy v w := by
    by_contra! h; exact hn (Prod.ext (by dsimp [dx] at h;omega) (by dsimp [dy] at h;omega))
  have he := Mixed.carrier_height hn hab ha hb
  rw [← he]
  change max (dx a b) (dy a b) / _ ≤ _
  by_cases hx : dy v w ≤ dx v w
  · have h' : dy a b ≤ dx a b := by
      apply Nat.le_of_mul_le_mul_left (c := dx v w) _ (by omega)
      exact hdetN.le.trans (Nat.mul_le_mul_right _ hx)
    simp only [proj,ite_eq_left hx,max_eq_left h']
    exact Nat.div_le_self _ _
  · have h' : dx a b ≤ dy a b := by
      apply Nat.le_of_mul_le_mul_left (c := dy v w) _ (by omega)
      exact hdetN.ge.trans (Nat.mul_le_mul_right _ (le_of_not_ge hx))
    simp only [proj,ite_eq_right hx,max_eq_right h']
    exact Nat.div_le_self _ _

private theorem bucket_gap {x y h : ℕ} (hh : 0 < h) (he : x/h = y/h) :
    ((x:ℤ)-y).natAbs < h := by
  have hx := Nat.mod_add_div x h
  have hy := Nat.mod_add_div y h
  rw [he] at hx
  have hx' := Nat.mod_lt x hh
  have hy' := Nat.mod_lt y hh
  omega

theorem line_count {n : ℕ} (v w : Point) (hn : v ≠ w) :
    ((board n).filter (col v w)).card ≤ n / lineHeight v w + 1 := by
  let d := lineHeight v w
  let key (a : Point) := proj v w a / d
  have hf : Set.MapsTo key ((board n).filter (col v w)) (range (n / d + 1)) := by
    intro a ha
    have hg : a.1 < n ∧ a.2 < n := by simpa [board] using (mem_filter.mp ha).1
    apply mem_range.mpr
    have ht : proj v w a ≤ n := by unfold proj;split <;> omega
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ht)
  have hi : Set.InjOn key ((board n).filter (col v w)) := by
    intro a ha b hb he
    by_contra hn'
    have hs := projected_separation hn hn' (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact (bucket_gap (height_positive hn) he).not_ge hs
  simpa [d] using card_le_card_of_injOn key hf hi

theorem height_le_side {n : ℕ} (v w : Point) (hv : v ∈ board n) (hw : w ∈ board n) :
    lineHeight v w ≤ n := by
  have h₁ : v.1 < n ∧ v.2 < n := by simpa [board] using hv
  have h₂ : w.1 < n ∧ w.2 < n := by simpa [board] using hw
  apply (Nat.div_le_self _ _).trans
  apply max_le <;> omega

theorem lineMass_tally {n : ℕ} (m : Point → ℝ) (v w : Point) (hn : v ≠ w)
    (u : ℝ) (hu : 0 ≤ u) (hm : ∀ x ∈ board n, m x ≤ u) :
    lineMass n m v w ≤ ((n : ℝ)/lineHeight v w + 1)*u := by
  classical
  have h₁ := Finset.sum_le_sum (s := (board n).filter (col v w))
    (fun x hx => hm x (mem_filter.mp hx).1)
  have h₂ : ((((board n).filter (col v w)).card : ℕ):ℝ) ≤
      ((n/lineHeight v w:ℕ):ℝ)+1 := by exact_mod_cast line_count (n:=n) v w hn
  have hh : 0 < (lineHeight v w:ℝ) := by exact_mod_cast height_positive hn
  have h₃ : ((n/lineHeight v w:ℕ):ℝ) ≤ (n:ℝ)/lineHeight v w := by
    apply (le_div_iff₀ hh).mpr; exact_mod_cast Nat.div_mul_le_self n (lineHeight v w)
  apply h₁.trans
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) hu

end Wavefront.JointScan.Paper

namespace Wavefront.SweepApplication

open JointScan JointScan.Paper NoThreeInLineWavefront Finset
open scoped Classical

theorem sharp_weight_cap (k : ℕ) (z : Point) :
    weight k z ≤ (31/10)/(6*(k:ℝ)) := by
  unfold weight
  split_ifs with h
  · unfold siteMass
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have hc : ((pattern (cell ⟨z.1,h.1⟩) (cell ⟨z.2,h.2⟩)):ℝ) ≤ 31 := by
      exact_mod_cast pattern_bound _ _
    have h' := mul_le_mul_of_nonneg_right (show scale ≤ 1 by norm_num [scale])
      (Nat.cast_nonneg (pattern (cell ⟨z.1,h.1⟩) (cell ⟨z.2,h.2⟩)) : (0:ℝ) ≤ _)
    linarith
  · positivity

theorem line_mass_height (k : ℕ) (hk : 0 < k) (v w : Point) (hv : v ∈ board (6*k))
    (hw : w ∈ board (6*k)) (hn : v ≠ w) :
    lineMass (6*k) (weight k) v w ≤ (31/5)/(lineHeight v w:ℝ) := by
  have hb := lineMass_tally (n:=6*k) (weight k) v w hn ((31/10)/(6*(k:ℝ)))
    (by positivity) (fun x _ => sharp_weight_cap k x)
  have hd : 0 < (lineHeight v w:ℝ) := by exact_mod_cast height_positive hn
  have hside : (lineHeight v w:ℝ) ≤ 6*(k:ℝ) := by exact_mod_cast height_le_side v w hv hw
  push_cast at hb
  apply hb.trans
  field_simp
  nlinarith

theorem long_line_mass (k : ℕ) (hk : 10 ≤ k) (v w : Point) (hn : v ≠ w)
    (hl : 3 < lineHeight v w) : lineMass (6*k) (weight k) v w ≤ 5/6 := by
  have hb := lineMass_tally (n:=6*k) (weight k) v w hn ((31/10)/(6*(k:ℝ)))
    (by positivity) (fun x _ => sharp_weight_cap k x)
  have hd : (4:ℝ) ≤ lineHeight v w := by exact_mod_cast hl
  have hk' : (10:ℝ) ≤ k := by exact_mod_cast hk
  have hh := div_le_div_of_nonneg_left (show 0 ≤ 6*(k:ℝ) by positivity) (by norm_num : (0:ℝ)<4) hd
  push_cast at hb
  apply hb.trans
  apply (mul_le_mul_of_nonneg_right (add_le_add hh (le_refl (1:ℝ))) (by positivity)).trans
  have h₀ : (0:ℝ)<6*k := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ h₀).mpr
  linarith

private def zembed : Point ↪ ℤ × ℤ where
  toFun x := ((x.1:ℤ),(x.2:ℤ))
  inj' := by intro x y he; apply Prod.ext <;> [have := congrArg Prod.fst he; have := congrArg Prod.snd he] <;> simpa using this

theorem all_line_mass (k : ℕ) (hk : 0 < k) (v w : Point) (hn : v ≠ w) :
    lineMass (6*k) (weight k) v w < 199/100 := by
  let T := (board (6*k)).filter (col v w)
  let S := T.map zembed
  have hg (z : ℤ × ℤ) (hz : z ∈ S) : PrellbergAxis.inGrid (6*k) z := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    have hh : x.1 < 6*k ∧ x.2 < 6*k := by simpa [board] using (mem_filter.mp hx).1
    change (0 ≤ (x.1:ℤ) ∧ (x.1:ℤ) < (6*k:ℕ)) ∧ (0 ≤ (x.2:ℤ) ∧ (x.2:ℤ) < (6*k:ℕ))
    exact ⟨⟨by positivity,by exact_mod_cast hh.1⟩,⟨by positivity,by exact_mod_cast hh.2⟩⟩
  have hc (z : ℤ × ℤ) (hz : z ∈ S) :
      ((zembed w).1-(zembed v).1)*(z.2-(zembed v).2) =
        ((zembed w).2-(zembed v).2)*(z.1-(zembed v).1) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    exact (mem_filter.mp hx).2
  have h := GridLines.determinant_line_capacity hk (s := scale) (by norm_num [scale])
    (by norm_num [scale]) (zembed v) (zembed w) (zembed.injective.ne hn) S hg hc
  let e : T ≃ S := Finset.equivMap _ _
  have he : (∑ x : T, weight k x.val) = ∑ z : S, let w := PrellbergAxis.gridSite z.val (hg _ z.property)
      siteMass scale k w.1 w.2 := by
    apply Fintype.sum_equiv e
    intro x
    have hx : x.val.1 < 6*k ∧ x.val.2 < 6*k := by simpa [board] using (mem_filter.mp x.property).1
    rw [weight,dite_eq_left hx]
    rfl
  change (∑ x ∈ T, weight k x) < _
  rw [← Finset.sum_attach T (fun x => weight k x)]
  exact he.trans_lt h

end Wavefront.SweepApplication
