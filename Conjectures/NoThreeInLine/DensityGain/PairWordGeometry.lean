import Conjectures.NoThreeInLine.DensityGain.PairWords
import Conjectures.NoThreeInLine.DensityGain.JointScanLineAccounting

/-! Every join between distinct labels of a clean word has large primitive
height, including the join within a newly inserted collinear pair. -/
namespace Wavefront.PairWords

open JointScan JointScan.Paper Finset

theorem height_symmetric (a b : Point) : lineHeight a b = lineHeight b a := by
  have swap (m n : ℕ) : ((m:ℤ)-n).natAbs = ((n:ℤ)-m).natAbs := by
    rw [← Int.natAbs_neg ((m:ℤ)-n),neg_sub]
  simp only [lineHeight,swap a.1 b.1,swap a.2 b.2]

private def longJoins (D : ℕ) (S : Finset Point) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → D < lineHeight a b

private theorem insert_long {D : ℕ} {S : Finset Point} {a : Point}
    (hS : longJoins D S) (h : ∀ b ∈ S, b ≠ a → D < lineHeight b a) :
    longJoins D (insert a S) := by
  intro x hx y hy hxy
  by_cases hxa : x = a
  · subst x
    have hym : y ∈ S := (mem_insert.mp hy).resolve_left hxy.symm
    rw [height_symmetric]
    exact h _ hym hxy.symm
  have hxm : x ∈ S := (mem_insert.mp hx).resolve_left hxa
  by_cases hya : y = a
  · subst y
    exact h _ hxm hxy
  exact hS _ hxm _ ((mem_insert.mp hy).resolve_left hya) hxy

private theorem fresh_long {D : ℕ} {S : Finset Point} {v a : Point}
    (hn : ¬ExceptionalPairMass.bad S v a D) :
    ∀ x ∈ insert v S, x ≠ a → D < lineHeight x a := by
  intro x hx hxa
  exact lt_of_not_ge (fun h => hn (Or.inr ⟨x,hx,hxa,h⟩))

private theorem add_pair {D : ℕ} {S : Finset Point} {v a b : Point} (h : longJoins D (insert v S))
    (hva : v ≠ a) (hab : a ≠ b) (hc : col v a b)
    (ha : ¬ExceptionalPairMass.bad S v a D) (hb : ¬ExceptionalPairMass.bad S v b D) :
    longJoins D (insert b (insert a (insert v S))) := by
  apply insert_long (insert_long h (fresh_long ha))
  intro x hx hxb
  rcases mem_insert.mp hx with rfl|hx
  · rw [Mixed.carrier_height hva hab (by simp [col,mul_comm]) hc]
    exact fresh_long ha _ (mem_insert_self ..) hva
  · exact fresh_long hb _ hx hxb

/-- The hypothesis only needs the first endpoint to differ from the root,
and the two endpoints to be distinct. -/
theorem clean_heights (v : Point) (D : ℕ) (l : List (Point × Point))
    (hp : ∀ q ∈ l, v ≠ q.1 ∧ q.1 ≠ q.2 ∧ col v q.1 q.2)
    (hc : ¬ SplitMomentSum.dirty (flag v D) l) :
    ∀ a ∈ insert v (seen l), ∀ b ∈ insert v (seen l), a ≠ b → D < lineHeight a b := by
  change longJoins D (insert v (seen l))
  induction l with
  | nil =>
    intro a ha b hb hab
    simp only [seen,mem_insert,notMem_empty,or_false] at ha hb
    exact (hab (ha.trans hb.symm)).elim
  | cons q l ih =>
    have hclean : ¬SplitMomentSum.dirty (flag v D) l := fun h => hc (Or.inl h)
    have hflag : ¬flag v D l q := fun h => hc (Or.inr h)
    obtain ⟨hva,hab,hcol⟩ := hp q (List.mem_cons_self ..)
    have ht := ih (fun p h => hp p (List.mem_cons_of_mem _ h)) hclean
    have he : insert v (seen (q::l)) = insert q.2 (insert q.1 (insert v (seen l))) := by
      ext x
      simp only [seen,mem_insert]
      tauto
    rw [he]
    exact add_pair ht hva hab hcol (fun h => hflag (Or.inl h)) (fun h => hflag (Or.inr h))

end Wavefront.PairWords
