import Conjectures.NoThreeInLine.DensityGain.JointScanMixedPaper
import Conjectures.NoThreeInLine.DensityGain.JointScanPairLimit

namespace Wavefront.JointScan.Mixed

open Finset
open Paper (Policy)

private def restricted {n : ℕ} (active : State n → Point → Prop) (A : Finset Point)
    (s : State n) (x : Point) : Prop := active s x ∧ x ∈ A

private theorem restricted_at {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (A : Finset Point) (s : State n) (x : Point) (hx : x ∈ A) :
    compensatedRule (restricted active A) m raw s x = compensatedRule active m raw s x := by
  classical
  unfold compensatedRule probabilityRule restricted
  split_ifs <;> first | rfl | tauto

private theorem restricted_scan {n : ℕ} (active : State n → Point → Prop) (m : Point → ℝ)
    (raw : Point → Coeff) (A : Finset Point) (order : List Point)
    (h : ∀ x ∈ order, x ∈ A) (s : State n) :
    scan (compensatedRule (restricted active A) m raw) order s =
      scan (compensatedRule active m raw) order s := by
  classical
  induction order generalizing s with
  | nil => rfl
  | cons x tail ih =>
    have hh := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [scan, scan]
    simp only [restricted_at active m raw A s x (h x (List.mem_cons_self ..)),hh]

/-- On the actual cancellation-controlled board scan, every pair pays the
off-line tolerance and one possible overshoot. Its joining line is charged
only when both observables retain factors there. -/
theorem criterion_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ x, 0 ≤ m x)
    (S required take : Finset Point) (hS : S ⊆ board n) (hpos : ∀ i ∈ take, 0 < m i)
    (mask : Mask) (htake : ∀ i ∈ take, ∀ x, mask i x = false)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (onLine : Finset Point → Bool) (bound : Finset Point → ℝ)
    (allow : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ∀ x, Paper.col v w x →
      mask v x = false → mask w x = false → onLine {v,w} = true)
    (hline : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → onLine {v,w} = true →
      ∀ o : State n, Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o →
        total (lineChance v w) o.history ≤ bound {v,w}) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => terminal S required take m (masked (Paper.criterion n ε m) mask) o.history) ≤
      Real.exp (4 * ∑ u ∈ S.powersetCard 2, ((n:ℝ)^(-ε/2) + β +
        if onLine u then bound u else 0)) := by
  classical
  let P := Paper.criterion n ε m
  let A : State n → Point → Prop := restricted (Paper.enabled P m) (board n)
  have he := restricted_scan (Paper.enabled P m) m (Paper.raw P) (board n) order hboard (initial n)
  change (scan (compensatedRule (Paper.enabled P m) m (Paper.raw P)) order (initial n)).expect _ ≤ _
  rw [← he]
  apply moment A S required take m (Paper.raw P) (masked P mask) hm hpos (masked_bounds P mask)
  · intro i hi h x
    simp [masked,htake i hi]
  · intro s x p hp
    by_cases hx : x ∈ board n
    · rw [show A = restricted (Paper.enabled P m) (board n) from rfl,restricted_at _ _ _ _ _ _ hx] at hp
      exact ((Paper.trial_chance_le P m small.1 (hm x) hp).trans (hcap x hx)).trans hhalf
    · unfold A restricted compensatedRule probabilityRule at hp
      split at hp
      next h => exact (hx h.1.1.2).elim
      next => contradiction
  · intro o ho pair hpair
    rw [show A = restricted (Paper.enabled P m) (board n) from rfl,he] at ho
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hpair
    obtain ⟨v,w,hne,rfl⟩ := card_eq_two.mp hcard
    have hv : v ∈ S := hsub (by simp)
    have hw : w ∈ S := hsub (by simp)
    have c := charged_pair P m small mask S take v w (hS hv) (hS hw) (onLine {v,w})
      (allow v hv w hw hne) order o path
    refine c.trans (add_le_add (Paper.pairTrace_overshoot ε m v w (hS hv) (hS hw) hne β hβ
      small.1 order (fun x hx => ⟨hm x,hcap x (hboard x hx)⟩) o path) ?_)
    cases hc : onLine {v,w}
    · simp
    · simpa using hline v hv w hw hne hc o path

end Wavefront.JointScan.Mixed

