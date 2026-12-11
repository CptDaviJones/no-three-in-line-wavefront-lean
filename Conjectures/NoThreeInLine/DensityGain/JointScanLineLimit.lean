import Conjectures.NoThreeInLine.DensityGain.JointScanLineFactor
import Conjectures.NoThreeInLine.DensityGain.JointScanPairLimit

namespace Wavefront.JointScan.Paper

open Finset

theorem lineTrace_before_breach {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w)
    (hC : 0 ≤ lineMass n m v w + 1/Real.log n) (past : List Visit)
    (hc : ¬occurred (criterion n ε m) past) :
    (lineTrace 3 v w past).S ≤ lineMass n m v w + 1/Real.log n := by
  cases past with
  | nil => exact hC
  | cons e past =>
    have ht : ¬occurred (criterion n ε m) past := fun b => hc (Or.inr b)
    have hnb := fun b => hc (Or.inl ((criterion_test n ε m e past ht).mpr b))
    exact le_of_not_gt (fun b => hnb ⟨v,hv,w,hw,hn,Or.inl b⟩)

theorem lineTrace_overshoot {n : ℕ} (ε : ℝ) (m : Point → ℝ) (v w : Point)
    (hv : v ∈ board n) (hw : w ∈ board n) (hn : v ≠ w)
    (hC : 0 ≤ lineMass n m v w + 1/Real.log n) (β : ℝ) (hb : 0 ≤ β ∧ β ≤ 1/2)
    (hK : 1 < (criterion n ε m).limit) (order : List Point)
    (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * (criterion n ε m).limit ≤ β)
    (o : State n) (path : Path (paperRule (criterion n ε m) m) order (initial n) o) :
    (lineTrace 3 v w o.history).S ≤ lineMass n m v w + 1/Real.log n + 2*β := by
  classical
  let P := criterion n ε m
  let C := lineMass n m v w + 1/Real.log n
  have run (order : List Point) (s o : State n) (path : Path (paperRule P m) order s o)
      (hm : ∀ x ∈ order, 0 ≤ m x ∧ m x * P.limit ≤ β)
      (hf : Fresh s.history) (hh : Half s.history)
      (hs : (lineTrace 3 v w s.history).S ≤ C + 2*β) : (lineTrace 3 v w o.history).S ≤ C+2*β := by
    induction path with
    | nil => exact hs
    | @cons x tail s s' o step rest ih =>
      have hmass := hm x (List.mem_cons_self ..)
      have htry (p : Chance) (hg : paperRule P m s x = some p) : p.val ≤ β :=
        (trial_chance_le P m hK hmass.1 hg).trans hmass.2
      have hhalf (p : Chance) (hg : paperRule P m s x = some p) {d : Decision} :
          Half (⟨x,p.val,d⟩ :: s.history) :=
        (half_cons _ _).mpr ⟨⟨p.property.1,(htry p hg).trans hb.2⟩,hh⟩
      have cb (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hg : paperRule P m s x = some p) :
          (lineTrace 3 v w (⟨x,p.val,d⟩ :: s.history)).S ≤ C + 2*β := by
        by_cases hc : col v w x
        · have g : ¬occurred P s.history := by
            intro h
            have he := every_later_trial_skipped P m s h x
            simp [he] at hg
          have hpre := lineTrace_before_breach ε m v w hv hw hn hC s.history g
          have hocc := trial_unsaturated P m hn hc s p hg
          obtain ⟨h₀,h₁⟩ := unsaturated_factor 3 v w s.history hf hh
          have hF : 1/2 ≤ (lineTrace 3 v w s.history).F := by
            rcases (show occupation v w s.history = 0 ∨ occupation v w s.history = 1 by omega)
              with h | h
            · linarith [h₀ h]
            · exact h₁ h
          have hi : p.val/(lineTrace 3 v w s.history).F ≤ 2*β := by
            apply (div_le_iff₀ (by linarith : 0 < (lineTrace 3 v w s.history).F)).mpr
            linarith [mul_le_mul_of_nonneg_left hF (by linarith [hb.1] : 0 ≤ 2*β),htry p hg]
          simpa [lineTrace,hd,hc,C] using add_le_add hpre hi
        · simpa [lineTrace,hc] using hs
      apply ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
        (path_fresh (.cons step (.nil _)) hf)
      · cases step with
        | skip => exact (half_cons _ _).mpr ⟨by norm_num, hh⟩
        | failure p hg | success p hg _ => exact hhalf p hg
      · cases step with
        | skip => simpa [lineTrace] using hs
        | failure p hg => exact cb p .failure (by decide) hg
        | success p hg _ => exact cb p .success (by decide) hg
  exact run order (initial n) o path hm trivial (by simp [Half,initial]) (by
    change 0 ≤ C+2*β; dsimp [C]; linarith [hb.1])

end Wavefront.JointScan.Paper
