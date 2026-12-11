import Conjectures.NoThreeInLine.DensityGain.JointScanDistinct

namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

theorem probability_cap {n : ℕ} (P : Paper.Policy) (m : Point → ℝ) (v : Point)
    (β : ℝ) (hβ : 0 ≤ β) (hK : 1 < P.limit) (hm : 0 ≤ m v ∧ m v * P.limit ≤ β)
    (order : List Point) (o : State n) (path : Path (Paper.paperRule P m) order (initial n) o) :
    0 ≤ chances v o.history ∧ chances v o.history ≤ β := by
  let I := fun s : State n => (0 ≤ chances v s.history ∧ chances v s.history ≤ β) ∧
      (tried v s.history = false → chances v s.history = 0)
  have init : I (initial n) := by simp [I,initial,chances,hβ]
  apply (path.invariant init ?_).1
  intro x s o step hs
  have branch (p : Chance) (d : Decision) (hd : d ≠ .skipped) (hp : Paper.paperRule P m s x = some p) :
      let h := (⟨x,p.val,d⟩ : Visit)::s.history
      (0 ≤ chances v h ∧ chances v h ≤ β) ∧ (tried v h = false → chances v h = 0) := by
    by_cases h : v = x
    · subst v
      have ht := (compensatedRule_some (Paper.enabled P m) m (Paper.raw P) hp).1
      have hzero := hs.2 ht
      have hsum : chances x (⟨x,p.val,d⟩::s.history) = p.val := by
        change (if x=x then p.val else 0)+chances x s.history = _
        simp [hzero]
      simp only [hsum,tried,decide_true,decide_eq_true hd,Bool.true_and,Bool.true_or,
        Bool.true_eq_false,false_implies,and_true]
      exact ⟨p.property.1,(Paper.trial_chance_le P m hK hm.1 hp).trans hm.2⟩
    · simpa [I,chances,tried,h] using hs
  cases step with
  | skip he => simpa [I,chances,tried] using hs
  | failure p hp => exact branch p .failure (by decide) hp
  | success p hp _ => exact branch p .success (by decide) hp

theorem trace_nonneg (P : Paper.Policy) (u w : Point) (h : List Visit) (hh : Paper.Half h) :
    0 ≤ Paper.pairTrace P u w h := by
  induction h with
  | nil => exact le_rfl
  | cons e past ih =>
    obtain ⟨he,hp⟩ := (Paper.half_cons _ _).mp hh
    apply add_nonneg (ih hp)
    unfold Paper.pairIncrement
    split
    · exact he.1
    · exact le_rfl

/-- All probabilistic estimates for the pair cancellation test are reduced
to the explicit finite sum of old/new site prices for a single witness
group. In particular its bound is never conditioned on preceding trials. -/
theorem pair_moment {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (order : List Point) (hb : ∀ i ∈ order, i ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (tol : (n:ℝ)^(-ε/2) ≤ 1)
    (hC : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ board n, ∀ w ∈ board n, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ)
    (u w : Point) (k : ℕ) {G : ℝ} (hG : 0 ≤ G)
    (cost : ∀ old ⊆ board n, old.card ≤ 3*k →
      ∑ g ∈ atoms n 3 u w, extension (cap β) m old (labels g) ≤ G) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => (Paper.pairTrace (Paper.criterion n ε m) u w o.history)^k) ≤
        Real.exp (4*((3*k).choose 2:ℝ)*(2+6/δ)) * G^k := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  have high := grouped_moment T (atoms n 3 u w) labels (board n) (fun t o => amplitude o.history t)
    m (cap β) k 3 (J := Real.exp (4*((3*k).choose 2:ℝ)*(2+6/δ)))
    (Real.exp_pos _).le hG (fun _ hg => labels_sites hg) (fun g _ => labels_length g)
    (fun i _ => hm i) (fun t _ => by cases h : t.pick <;> simp [cap,h,hβ.1]) ?_ ?_ cost
  · apply le_trans (expect_mono_support T ?_) high
    intro o ho
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    have hf := Paper.path_half small.1 (fun i hi => ⟨hm i,(hcap i hi).trans hβ.2⟩) path hb
      (by simp [initial,Paper.Half])
    have hn := trace_nonneg P u w o.history hf
    have h := witness_domination P m small u w order hb o path
    rw [witness_expansion] at h
    exact pow_le_pow_left₀ hn h k
  · intro o ho t ht
    have path := path_of_support (Paper.paperRule P m) order (initial n) o ho
    cases h : t.pick
    · simpa [amplitude,cap,h] using probability_cap P m t.site β hβ.1 small.1
        ⟨hm t.site,hcap t.site ht⟩ order o path
    · simp [amplitude,cap,h]
      split <;> norm_num
  · intro l hl hn hk
    exact distinct_moment ε m small hm order hb β δ hβ hd hcap tol hC short long l hl hn (3*k) hk

end Wavefront.JointScan.Mixed.Groups



