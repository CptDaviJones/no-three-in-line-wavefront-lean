import Conjectures.NoThreeInLine.DensityGain.JointScanCorrelation
import Conjectures.NoThreeInLine.DensityGain.JointScanLineSpending
import Conjectures.NoThreeInLine.DensityGain.JointScanLineAccounting

namespace Wavefront.JointScan.Mixed

open Finset
open scoped Classical

private theorem mass_swap (n : ℕ) (m : Point → ℝ) (v w : Point) :
    Paper.lineMass n m w v = Paper.lineMass n m v w := by
  classical
  unfold Paper.lineMass
  congr 1
  ext x
  simp only [mem_filter]
  apply and_congr_right
  intro _
  unfold Paper.col
  constructor <;> intro h <;> linear_combination -h

/-- Symmetric representing value for the joining line of a two-point set. -/
noncomputable def joinMass (n : ℕ) (m : Point → ℝ) (u : Finset Point) : ℝ :=
  (∑ v ∈ u, ∑ w ∈ u, if v = w then 0 else Paper.lineMass n m v w)/2

theorem joinMass_pair (n : ℕ) (m : Point → ℝ) {v w : Point} (h : v ≠ w) :
    joinMass n m {v,w} = Paper.lineMass n m v w := by
  simp [joinMass,h,Ne.symm h,mass_swap n m v w]

noncomputable def paysLine (mask : Mask) (u : Finset Point) : Bool := by
  classical exact decide (∃ v ∈ u, ∃ w ∈ u, v ≠ w ∧
    ∃ x, Paper.col v w x ∧ mask v x = false ∧ mask w x = false)

/-- Full finite mixed-moment bound of Lemma 3 on the actual stopped scan.
All assumptions concern deterministic masses, capacity margins and the
prechosen set of line deletions. -/
theorem finite_lemma_three {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (S required take : Finset Point) (hS : S ⊆ board n) (hpos : ∀ i ∈ take, 0 < m i)
    (mask : Mask) (htake : ∀ i ∈ take, ∀ x, mask i x = false)
    (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β δ : ℝ) (hβ : 0 ≤ β ∧ β ≤ 1/2) (hd : 0 < δ)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β)
    (hC : ∀ v ∈ S, ∀ w ∈ S, v ≠ w →
      0 ≤ Paper.lineMass n m v w + 1/Real.log n)
    (short : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → Paper.lineHeight v w ≤ 3 →
      Paper.lineMass n m v w + 1/Real.log n ≤ 2-δ)
    (long : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → 3 < Paper.lineHeight v w →
      Paper.lineMass n m v w + 1/Real.log n ≤ 1-δ) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => terminal S required take m (masked (Paper.criterion n ε m) mask) o.history) ≤
      Real.exp (4 * ∑ u ∈ S.powersetCard 2, ((n:ℝ)^(-ε/2) + β +
        if paysLine mask u then (2/δ)*(joinMass n m u + 1/Real.log n + 2*β) else 0)) := by
  classical
  apply criterion_moment ε m small hm S required take hS hpos mask htake order hboard
    β hβ.1 hβ.2 hcap (paysLine mask) (fun u => (2/δ)*(joinMass n m u + 1/Real.log n + 2*β))
  · intro v _ w _ h x hx hv hw
    exact decide_eq_true ⟨v,by simp,w,by simp,h,x,hx,hv,hw⟩
  · intro v hv w hw h _ o path
    rw [joinMass_pair n m h]
    exact Paper.line_chance_budget ε m v w (hS hv) (hS hw) h δ β hd hβ
      (hC v hv w hw h) (short v hv w hw h) (long v hv w hw h) small.1
      (fun x hx => ⟨hm x,hcap x hx⟩) order hboard o path

/-- Markov's inequality at any positive threshold for a single actual
running line test, with no probabilistic premises. Taking an even power
keeps it applicable to every real-valued integrand. -/
theorem lineTrace_tail {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (small : Paper.Small (Paper.criterion n ε m) m n) (hm : ∀ i, 0 ≤ m i)
    (a b : Point) (hab : a ≠ b) (order : List Point) (hboard : ∀ x ∈ order, x ∈ board n)
    (β : ℝ) (hβ : 0 ≤ β) (hhalf : β ≤ 1/2)
    (hcap : ∀ x ∈ board n, m x * (Paper.criterion n ε m).limit ≤ β) (k : ℕ) (t : ℝ) (ht : 0 < t) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => if t < (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S then (1:ℝ) else 0) ≤
      Real.exp (4*((2*k).choose 2 : ℝ)*((n:ℝ)^(-ε/2)+β))*
        ((Paper.lineMass n m a b + (2*k:ℕ)*(2*β))/t)^(2*k) := by
  classical
  let T := scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)
  let Y := fun o : State n => (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S
  have high := lineTrace_moment ε m small hm a b hab order hboard β hβ hhalf hcap (2*k)
  have he := probability_le T (fun o => t < Y o) (fun o => Y o ^ (2*k))
    (pow_pos ht (2*k)) (fun o _ => by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (fun o _ hh => pow_le_pow_left₀ ht.le hh.le _) high
  simpa only [div_pow,mul_div_assoc,T,Y] using he

end Wavefront.JointScan.Mixed

