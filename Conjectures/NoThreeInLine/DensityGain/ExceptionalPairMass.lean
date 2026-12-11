import Conjectures.NoThreeInLine.DensityGain.PencilOverlap
import Conjectures.NoThreeInLine.DensityGain.JointScanLineMass

/-! Deterministic cost of exceptional pairs in the fixed-order moment
expansion. An endpoint already used in a monomial has unit cost. -/
namespace Wavefront.ExceptionalPairMass
open JointScan JointScan.Paper JointScan.Paper.Pencils SweepApplication Finset
open scoped Classical

noncomputable def cost (k : ℕ) (old : Finset Point) (x : Point) : ℝ :=
  if x ∈ old then 1 else weight k x

theorem cost_nonneg (k : ℕ) (old : Finset Point) (x : Point) : 0 ≤ cost k old x := by
  unfold cost; split_ifs
  · norm_num
  · exact weight_nonneg k x

theorem cost_sum (k : ℕ) (old S : Finset Point) :
    (∑ x ∈ S, cost k old x) ≤ (∑ x ∈ S, weight k x)+old.card := by
  calc
    _ ≤ ∑ x ∈ S, (weight k x + if x ∈ old then (1:ℝ) else 0) := by
      apply sum_le_sum; intro x _
      unfold cost
      split_ifs <;> linarith [weight_nonneg k x]
    _ = (∑ x ∈ S, weight k x) + ((S ∩ old).card:ℝ) := by simp [sum_add_distrib]
    _ ≤ _ := by
      gcongr
      exact inter_subset_right

private theorem bounded_line {k : ℕ} (hk : 0 < k) (v x : Point) (h : v ≠ x) (old : Finset Point) :
    (∑ y ∈ (board (6*k)).filter (col v x), cost k old y) ≤ 2+old.card := by
  apply (cost_sum ..).trans (add_le_add_left _ _)
  exact (all_line_mass k hk v x h).le.trans (by norm_num)

def bad (old : Finset Point) (v x : Point) (D : ℕ) : Prop :=
  x ∈ old ∨ ∃ a ∈ insert v old, a ≠ x ∧ lineHeight a x ≤ D

private theorem low_card (k D : ℕ) (a : Point) (ha : a ∈ board (6*k)) :
    ((board (6*k)).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)).card ≤
      (2*D+1)^2*(6*k+1) := by
  have he := exceptional_count (6*k) a ha (square D)
  apply (card_le_card (t := (board (6*k)).filter (fun x => prim a x ∈ square D)) _).trans
  · simpa only [square,card_product,side_card,pow_two] using he
  · intro x hx
    obtain ⟨hb,hax,hd⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hb,mem_square ((height_eq hax).symm.trans_le hd)⟩

private theorem low_mass {k : ℕ} (hk : 0 < k) (D : ℕ) (a : Point) (ha : a ∈ board (6*k)) :
    (∑ x ∈ (board (6*k)).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D), weight k x)
      ≤ 8*(2*(D:ℝ)+1)^2 := by
  let S := (board (6*k)).filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)
  have hc : (S.card:ℝ) ≤ (2*(D:ℝ)+1)^2*(6*(k:ℝ)+1) := by exact_mod_cast low_card k D a ha
  have hpos : (0:ℝ) < 6*k := by positivity
  calc
    _ ≤ ∑ x ∈ S, 4/(6*(k:ℝ)) := sum_le_sum (fun x _ => weight_cap k x)
    _ = (S.card:ℝ)*(4/(6*(k:ℝ))) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    _ ≤ _ := by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hpos).2
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have h := mul_nonneg (sq_nonneg (2*(D:ℝ)+1)) (show (0:ℝ) ≤ 6*k-1 by linarith)
      nlinarith only [h]

private theorem union_bound {α : Type*} [DecidableEq α] (S T : Finset α) (m : α → ℝ)
    (hm : ∀ a, 0 ≤ m a) : (∑ a ∈ S ∪ T, m a) ≤ (∑ a ∈ S, m a) + ∑ a ∈ T, m a := by
  have h := sum_union_inter (s₁ := S) (s₂ := T) (f := m)
  linarith [sum_nonneg (s := S ∩ T) (fun a _ => hm a)]

private theorem cover_bound {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α)
    (L : α → Finset β) (m : β → ℝ) (hm : ∀ b, 0 ≤ m b) :
    (∑ b ∈ A.biUnion L, m b) ≤ ∑ a ∈ A, ∑ b ∈ L a, m b := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A ha ih =>
    rw [biUnion_insert,sum_insert ha]
    exact (union_bound _ _ m hm).trans (add_le_add_right ih _)

theorem bad_mass {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k)) (old : Finset Point)
    (ho : old ⊆ board (6*k)) (D : ℕ) :
    (∑ x ∈ (board (6*k)).filter (fun x => bad old v x D), cost k old x) ≤
      2*old.card+(old.card+1)*(8*(2*(D:ℝ)+1)^2) := by
  classical
  let B := board (6*k)
  let anchors := insert v old
  let L (a : Point) := B.filter (fun x => a ≠ x ∧ lineHeight a x ≤ D)
  let G := B.filter (fun x => bad old v x D)
  have hsub : G ⊆ old ∪ anchors.biUnion L := by
    intro x hx
    obtain ⟨hb,hh⟩ := mem_filter.mp hx
    rcases hh with h | ⟨a,ha,hh⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hb,hh⟩⟩)
  have hu : (∑ x ∈ G, weight k x) ≤
      (∑ x ∈ old, weight k x) + ∑ a ∈ anchors, ∑ x ∈ L a, weight k x := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => weight_nonneg k x)).trans
    exact (union_bound _ _ _ (weight_nonneg k)).trans
      (add_le_add_right (cover_bound anchors L _ (weight_nonneg k)) _)
  have ho' : (∑ x ∈ old, weight k x) ≤ old.card := by
    apply (sum_le_sum (g := fun _ => (1:ℝ)) (fun x _ => (weight_cap k x).trans ?_)).trans_eq (by simp)
    apply (div_le_iff₀ (by positivity : 0 < 6*(k:ℝ))).2
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hL : (∑ a ∈ anchors, ∑ x ∈ L a, weight k x) ≤
      (old.card+1)*(8*(2*(D:ℝ)+1)^2) := by
    apply (sum_le_sum (g := fun _ => 8*(2*(D:ℝ)+1)^2) (fun a ha => low_mass hk D a
      ((mem_insert.mp ha).elim (fun h => h ▸ hv) (fun h => ho h)))).trans
    rw [sum_const,nsmul_eq_mul]
    gcongr
    exact_mod_cast card_insert_le v old
  have ht := cost_sum k old G
  linarith

end Wavefront.ExceptionalPairMass
