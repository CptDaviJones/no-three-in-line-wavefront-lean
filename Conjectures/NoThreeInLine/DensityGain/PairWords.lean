import Conjectures.NoThreeInLine.DensityGain.ExceptionalPairMass
import Conjectures.NoThreeInLine.DensityGain.SplitMomentSum
import Conjectures.NoThreeInLine.DensityGain.JointScanWitnessGroups
import Conjectures.NoThreeInLine.DensityGain.JointScanEarlierPairs

/-! Site sets, masses and random monomials of words of earlier pairs. -/
namespace Wavefront.PairWords
open JointScan JointScan.Paper JointScan.Mixed.Groups ExceptionalPairMass Finset SweepApplication
open scoped Classical

abbrev Pair := Point × Point

def seen : List Pair → Finset Point
  | [] => ∅
  | q::l => insert q.1 (insert q.2 (seen l))

def flag (v : Point) (D : ℕ) (l : List Pair) (q : Pair) : Prop :=
  bad (seen l) v q.1 D ∨ bad (seen l) v q.2 D

noncomputable def fee (k : ℕ) (l : List Pair) (q : Pair) : ℝ :=
  cost k (seen l) q.1 * cost k (seen l) q.2

def tags : List Pair → List Tag
  | [] => []
  | q::l => ⟨q.1,true⟩ :: ⟨q.2,false⟩ :: tags l

@[simp] theorem tags_length (l : List Pair) : (tags l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [tags,ih]; omega

theorem tag_sites (l : List Pair) : (ids (tags l)).toFinset = seen l := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [tags,ids,seen,←ih]

theorem seen_card (l : List Pair) : (seen l).card ≤ 2*l.length := by
  induction l with
  | nil => simp [seen]
  | cons q l ih =>
    have h₁ := card_insert_le q.1 (insert q.2 (seen l))
    have h₂ := card_insert_le q.2 (seen l)
    simp only [seen,List.length_cons]
    omega

theorem seen_subset {A : Finset Point} (l : List Pair) (h : ∀ q ∈ l, q.1 ∈ A ∧ q.2 ∈ A) :
    seen l ⊆ A := by
  induction l with
  | nil => simp [seen]
  | cons q l ih =>
    exact insert_subset (h q (by simp)).1 (insert_subset (h q (by simp)).2 (ih (fun t ht => h t (by simp [ht]))))

theorem mass_word (k : ℕ) (l : List Pair) (hne : ∀ q ∈ l, q.1 ≠ q.2) :
    SplitMomentSum.price (fee k) l = ∏ z ∈ seen l, weight k z := by
  induction l with
  | nil => simp [seen,SplitMomentSum.price]
  | cons q l ih =>
    have hq := hne q (by simp)
    rw [SplitMomentSum.price,ih (fun t ht => hne t (by simp [ht]))]
    by_cases h1 : q.1 ∈ seen l <;> by_cases h2 : q.2 ∈ seen l <;>
      simp [seen,fee,cost,h1,h2,hq,mul_assoc]

noncomputable def randomTerm (k : ℕ) (q : Pair) (o : State (6*k)) : ℝ :=
  amplitude o.history ⟨q.1,true⟩ * amplitude o.history ⟨q.2,false⟩

theorem payoff_tags (k : ℕ) (l : List Pair) (o : State (6*k)) :
    SplitMomentSum.payoff (randomTerm k) l o = eval (amplitude o.history) (tags l) := by
  induction l with
  | nil => rfl
  | cons q l ih => simp [SplitMomentSum.payoff,tags,eval,randomTerm,ih,mul_assoc]

structure AdmissiblePair (n : ℕ) (v : Point) (q : Pair) : Prop where
  board_left : q.1 ∈ board n
  board_right : q.2 ∈ board n
  root_left : v ≠ q.1
  root_right : v ≠ q.2
  distinct : q.1 ≠ q.2
  line : col v q.1 q.2

theorem admissible_prior {n : ℕ} (v : Point)
    {q : Pair} (h : q ∈ priorPairs (radialOrder n) v) : AdmissiblePair n v q := by
  have ⟨ha,hb,hc⟩ := prior_endpoints (radialOrder n) v q.1 q.2 h
  have ⟨hab,hav,hbv⟩ := prior_distinct v (radialOrder n) (radialOrder_nodup n) h
  have hb' (x : Point) (hx : x ∈ radialOrder n) : x ∈ board n := by
    simpa [board] using (mem_radialOrder n x).1 hx
  exact ⟨hb' _ ha,hb' _ hb,hav.symm,hbv.symm,hab,hc⟩

end Wavefront.PairWords
