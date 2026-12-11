import Conjectures.NoThreeInLine.DensityGain.JointScanWitnesses
import Conjectures.NoThreeInLine.DensityGain.JointScanGroupedMoment

namespace Wavefront.JointScan.Mixed.Groups

open Finset
open scoped Classical

abbrev Atom := Σ _ : Point, Option Point × Option Point

noncomputable def atoms (n H : ℕ) (u w : Point) : Finset Atom :=
  (offLine n u w).sigma (fun i => (choices n H u w i) ×ˢ (choices n H w u i))

def mark : Option Point → List Tag
  | none => []
  | some i => [⟨i,true⟩]

def labels (g : Atom) : List Tag := ⟨g.1,false⟩ :: (mark g.2.1 ++ mark g.2.2)

noncomputable def cap (β : ℝ) (t : Tag) : ℝ := if t.pick then 1 else β

noncomputable def amplitude (h : List Visit) (t : Tag) : ℝ :=
  if t.pick then (if t.site ∈ Paper.selected h then 1 else 0) else chances t.site h

theorem labels_length (g : Atom) : (labels g).length ≤ 3 := by
  obtain ⟨i,j,k⟩ := g
  cases j <;> cases k <;> norm_num [labels,mark]

theorem labels_sites {n H : ℕ} {u w : Point} {g : Atom} (hg : g ∈ atoms n H u w)
    (t : Tag) (ht : t ∈ labels g) : t.site ∈ board n := by
  classical
  obtain ⟨i,j,k⟩ := g
  obtain ⟨hi,hjk⟩ := mem_sigma.mp hg
  obtain ⟨hj,hk⟩ := mem_product.mp hjk
  have unit (u w : Point) (j : Option Point) (h : j ∈ choices n H u w i)
      (t : Tag) (ht : t ∈ mark j) : t.site ∈ board n := by
    cases j with
    | none => simp [mark] at ht
    | some j =>
      simp [mark] at ht
      subst t
      by_cases sh : Paper.lineHeight u i ≤ H
      · simp [choices,sh] at h
      · simpa [choices,sh,witnessSites] using (show j ∈ board n by
          have hh : j ∈ witnessSites n u w i := by simpa [choices,sh] using h
          exact (mem_filter.mp hh).1)
  rcases List.mem_cons.mp ht with rfl|ht
  · exact (mem_filter.mp hi).1
  · rcases List.mem_append.mp ht with h|h
    · exact unit _ _ _ hj _ h
    · exact unit _ _ _ hk _ h

theorem witness_expansion (n H : ℕ) (u w : Point) (h : List Visit) :
    witnessPoly n H u w h (Paper.selected h) =
      ∑ g ∈ atoms n H u w, eval (amplitude h) (labels g) := by
  classical
  rw [atoms,sum_sigma]
  apply sum_congr rfl
  intro i hi
  rw [sum_product]
  change chances i h * ((∑ j ∈ choices n H u w i, bit (Paper.selected h) j)*
      (∑ k ∈ choices n H w u i, bit (Paper.selected h) k)) = _
  rw [sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro k hk
  cases j <;> cases k <;> simp [labels,mark,eval,amplitude,bit]

end Wavefront.JointScan.Mixed.Groups

