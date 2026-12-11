import Conjectures.NoThreeInLine.DensityGain.JointScanLineRatio
import Conjectures.NoThreeInLine.DensityGain.JointScanMixedPaper

namespace Wavefront.JointScan.Paper

open Finset

private theorem snoc_path {n : ℕ} {rule : Rule n} {pre : List Point} {x : Point} {s o u : State n}
    (h : Path rule pre s o) (step : Step rule x o u) : Path rule (pre ++ [x]) s u := by
  induction h with
  | nil => exact .cons step (.nil _)
  | cons hs _ ih => exact .cons hs (ih step)

theorem factor_upper {H : ℕ} {v w : Point} {past : List Visit} {δ : ℝ} (hd : 0 < δ)
    (hr : Ratios H v w past) (hF : 0 < (lineTrace H v w past).F) (hj : occupation v w past < 2)
    (hs : lineHeight v w ≤ H → δ ≤ 2-(lineTrace H v w past).S)
    (hl : H < lineHeight v w → δ ≤ 1-(lineTrace H v w past).S) :
    (lineTrace H v w past).F ≤ 2/δ := by
  apply (le_div_iff₀ hd).mpr
  by_cases h : lineHeight v w ≤ H
  · have h₁ := mul_le_mul_of_nonneg_left (hs h) hF.le
    rw [hr.1 h] at h₁
    exact h₁.trans (sub_le_self _ (Nat.cast_nonneg _))
  · have h₁ := hr.2 (lt_of_not_ge h) hj
    have h₂ := hl (lt_of_not_ge h)
    have h₃ : δ ≤ 1 / (lineTrace H v w past).F := by linarith
    have h₄ := (le_div_iff₀ hF).mp h₃
    linarith only [h₄,show δ*(lineTrace H v w past).F = (lineTrace H v w past).F*δ from mul_comm ..]

/-- Every on-line trial sees F bounded by 2/δ where the previous S
threshold stays δ below two on a short line or one on a long line. -/
theorem pretrial_factor_bound {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w x : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w) (hc : col v w x)
    (δ : ℝ) (hd : 0 < δ) (hC : 0 ≤ lineMass n m v w + 1/Real.log n)
    (hs : lineHeight v w ≤ 3 → lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (hl : 3 < lineHeight v w → lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (hK : 1 < (criterion n ε m).limit) (hm : ∀ y ∈ board n, 0 ≤ m y ∧
      m y * (criterion n ε m).limit ≤ 1/2) (pre : List Point) (hboard : ∀ y ∈ pre, y ∈ board n)
    (s : State n) (reach : Path (paperRule (criterion n ε m) m) pre (initial n) s)
    (p : Chance) (hg : paperRule (criterion n ε m) m s x = some p) :
    0 < (lineTrace 3 v w s.history).F ∧ (lineTrace 3 v w s.history).F ≤ 2/δ := by
  let P := criterion n ε m
  have hr := line_ratios P m v w hn hK pre (fun y hy => hm y (hboard y hy)) s reach
  have hq : ¬occurred P s.history := by
    intro h
    have he := every_later_trial_skipped P m s h x
    change paperRule P m s x = some p at hg
    simp [he] at hg
  have ht := lineTrace_before_breach ε m v w hv hw hn hC s.history hq
  have hj := trial_unsaturated P m hn hc s p hg
  have hf := path_fresh reach trivial
  have hp := path_half hK hm reach hboard (by simp [Half,initial])
  have hf' := unsaturated_factor 3 v w s.history hf hp
  have hpos : 0 < (lineTrace 3 v w s.history).F := by
    rcases (show occupation v w s.history = 0 ∨ occupation v w s.history = 1 by omega) with hz|hz
    · linarith [hf'.1 hz]
    · linarith [hf'.2 hz]
  exact ⟨hpos,factor_upper hd hr hpos hj (fun h => by linarith [hs h]) (fun h => by linarith [hl h])⟩

/-- Equation (7) for the actual line-trial probabilities. The line factor
in the mixed-moment fee is controlled by its pre-trial bound, and the sum
contains the final, possibly threshold-crossing trial. -/
theorem line_chance_budget {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w) (δ β : ℝ)
    (hd : 0 < δ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hC : 0 ≤ lineMass n m v w + 1/Real.log n)
    (hs : lineHeight v w ≤ 3 → lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (hl : 3 < lineHeight v w → lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (hK : 1 < (criterion n ε m).limit) (hm : ∀ y ∈ board n,
      0 ≤ m y ∧ m y * (criterion n ε m).limit ≤ β) (order : List Point) (hboard : ∀ y ∈ order, y ∈ board n)
    (o : State n) (path : Path (paperRule (criterion n ε m) m) order (initial n) o) :
    Mixed.total (Mixed.lineChance v w) o.history ≤ (2/δ)*(lineMass n m v w + 1/Real.log n + 2*β) := by
  classical
  let P := criterion n ε m
  let charge := Mixed.total (Mixed.lineChance v w)
  let C := 2/δ
  have hhalf (y) (hy : y ∈ board n) := And.intro (hm y hy).1 ((hm y hy).2.trans hβ.2)
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hboard : ∀ y ∈ order, y ∈ board n) (pre : List Point) (hbpre : ∀ y ∈ pre, y ∈ board n)
      (reach : Path (paperRule P m) pre (initial n) s)
      (h₀ : charge s.history ≤ C*(lineTrace 3 v w s.history).S) :
      charge o.history ≤ C*(lineTrace 3 v w o.history).S := by
    induction path generalizing pre with
    | nil => exact h₀
    | @cons x tail s s' o step rest ih =>
      have hx := hboard x (List.mem_cons_self ..)
      have cb (p : Chance) (d : Decision) (htr : d ≠ .skipped) (hg : paperRule P m s x = some p) :
          charge (⟨x,p.val,d⟩ :: s.history) ≤ C*(lineTrace 3 v w (⟨x,p.val,d⟩ :: s.history)).S := by
        by_cases hc : col v w x
        · obtain ⟨hf,hupper⟩ := pretrial_factor_bound ε m v w x hv hw hn hc δ hd hC hs hl hK
            hhalf pre hbpre s reach p hg
          have hinc : p.val ≤ C*(p.val/(lineTrace 3 v w s.history).F) := by
            rw [← mul_div_assoc,le_div_iff₀ hf]
            dsimp [C]
            simpa only [mul_comm p.val] using mul_le_mul_of_nonneg_right hupper p.property.1
          simpa [charge,Mixed.total,Mixed.lineChance,lineTrace,htr,hc,mul_add] using add_le_add h₀ hinc
        · simpa [charge,Mixed.total,Mixed.lineChance,lineTrace,htr,hc] using h₀
      apply ih (fun y hy => hboard y (List.mem_cons_of_mem _ hy)) (pre ++ [x])
        (fun y hy => by rcases List.mem_append.mp hy with h|h
                        · exact hbpre y h
                        · simpa only [List.mem_singleton.mp h] using hx)
        (snoc_path reach step)
      cases step with
      | skip => simpa [charge,Mixed.total,lineTrace] using h₀
      | failure p hg => exact cb p .failure (by decide) hg
      | success p hg _ => exact cb p .success (by decide) hg
  have he := run order (initial n) o path hboard [] (by simp) (.nil _) (by simp [charge,Mixed.total,lineTrace,initial])
  exact he.trans (mul_le_mul_of_nonneg_left (lineTrace_overshoot ε m v w hv hw hn hC β hβ hK order
    (fun y hy => hm y (hboard y hy)) o path) (by dsimp [C];positivity))

end Wavefront.JointScan.Paper
