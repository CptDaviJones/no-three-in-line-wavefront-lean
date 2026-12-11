import Conjectures.NoThreeInLine.DensityGain.ExceptionalPairMass

/-! Fixed-moment extension estimate for the actual grid pair geometry.
Each exceptional pair has a previous endpoint or a short join. -/
namespace Wavefront.ExceptionalPairMass
open JointScan JointScan.Paper SweepApplication Finset
open scoped Classical

noncomputable def exceptionalBudget (M D : ℕ) : ℝ :=
  2*(2+M)*(2*(M:ℝ)+(M+1)*(8*(2*(D:ℝ)+1)^2))

noncomputable def productCost (k : ℕ) (old : Finset Point) (p : Point × Point) :=
  cost k old p.1 * cost k old p.2

private theorem line_bound {k : ℕ} (hk : 0 < k) (v x : Point) (h : v ≠ x) (old : Finset Point) :
    (∑ y ∈ (board (6*k)).filter (col v x), cost k old y) ≤ 2+old.card := by
  apply (cost_sum ..).trans (add_le_add_left _ _)
  exact (all_line_mass k hk v x h).le.trans (by norm_num)

private theorem first_bad {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (old : Finset Point) (ho : old ⊆ board (6*k)) (D : ℕ) (A : Finset (Point × Point))
    (hA : ∀ q ∈ A, q.1 ∈ board (6*k) ∧ q.2 ∈ board (6*k) ∧ v ≠ q.1 ∧ col v q.1 q.2) :
    (∑ q ∈ A.filter (fun q => bad old v q.1 D), productCost k old q) ≤
      (2+old.card)*(2*old.card+(old.card+1)*(8*(2*(D:ℝ)+1)^2)) := by
  let B := board (6*k)
  let G := B.filter (fun x => bad old v x D ∧ v ≠ x)
  let T := (G ×ˢ B).filter (fun q => col v q.1 q.2)
  have hsub : A.filter (fun q => bad old v q.1 D) ⊆ T := by
    intro q hq
    obtain ⟨h,hb⟩ := mem_filter.mp hq
    obtain ⟨hx,hy,hn,hc⟩ := hA q h
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hx,hb,hn⟩,hy⟩,hc⟩
  have hcheap : (∑ q ∈ T, productCost k old q) =
      ∑ x ∈ G, cost k old x * ∑ y ∈ B.filter (col v x), cost k old y := by
    simp only [T,sum_filter,sum_product,productCost,mul_sum]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    split_ifs <;> simp
  have hnon := cost_nonneg k old
  have hG : G ⊆ B.filter (fun x => bad old v x D) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.1⟩
  calc
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => mul_nonneg (hnon q.1) (hnon q.2))
    _ = _ := hcheap
    _ ≤ ∑ x ∈ G, cost k old x * (2+old.card) := sum_le_sum (fun x hx =>
      mul_le_mul_of_nonneg_left (line_bound hk v x (mem_filter.mp hx).2.2 old) (hnon x))
    _ = (2+old.card)*(∑ x ∈ G, cost k old x) := by rw [←sum_mul,mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg hG (fun x _ _ => hnon x)).trans (bad_mass hk v hv old ho D))
      (by positivity)

theorem exceptional_extension {k : ℕ} (hk : 0 < k) (v : Point) (hv : v ∈ board (6*k))
    (old : Finset Point) (ho : old ⊆ board (6*k)) (D : ℕ) (A : Finset (Point × Point))
    (hA : ∀ q ∈ A, q.1 ∈ board (6*k) ∧ q.2 ∈ board (6*k) ∧
      v ≠ q.1 ∧ v ≠ q.2 ∧ col v q.1 q.2) :
    (∑ q ∈ A.filter (fun q => bad old v q.1 D ∨ bad old v q.2 D), productCost k old q) ≤
      exceptionalBudget old.card D := by
  let R := A.filter (fun q => bad old v q.1 D)
  let S := A.filter (fun q => bad old v q.2 D)
  have hr := first_bad hk v hv old ho D A (fun q h =>
    ⟨(hA q h).1,(hA q h).2.1,(hA q h).2.2.1,(hA q h).2.2.2.2⟩)
  have hs := first_bad hk v hv old ho D (A.image Prod.swap) (by
    intro r hr'
    obtain ⟨z,hz,he⟩ := mem_image.mp hr'
    subst r
    exact ⟨(hA z hz).2.1,(hA z hz).1,(hA z hz).2.2.2.1,col_swap (hA z hz).2.2.2.2⟩)
  have he : (A.image Prod.swap).filter (fun q => bad old v q.1 D) = S.image Prod.swap := by
    ext q
    simp only [S,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨t,ht,rfl⟩,hb⟩
      exact ⟨t,⟨ht,hb⟩,rfl⟩
    · rintro ⟨t,⟨ht,hb⟩,rfl⟩
      exact ⟨⟨t,ht,rfl⟩,hb⟩
  have hinj : ∀ x ∈ S, ∀ y ∈ S, Prod.swap x = Prod.swap y → x = y :=
    fun _ _ _ _ he => Prod.swap_injective he
  rw [he,sum_image hinj] at hs
  have hsym (q : Point × Point) : productCost k old q.swap = productCost k old q := mul_comm _ _
  simp_rw [hsym] at hs
  have hu : A.filter (fun q => bad old v q.1 D ∨ bad old v q.2 D) = R ∪ S := by
    ext q
    simp [R,S,and_or_left]
  rw [hu]
  have hI := sum_union_inter (s₁ := R) (s₂ := S) (f := productCost k old)
  have h0 := sum_nonneg (s := R ∩ S) (fun q _ =>
    mul_nonneg (cost_nonneg k old q.1) (cost_nonneg k old q.2))
  change (∑ q ∈ R, productCost k old q) ≤ _ at hr
  change 0 ≤ ∑ q ∈ R ∩ S, productCost k old q at h0
  calc
    _ ≤ (∑ q ∈ R, productCost k old q) + ∑ q ∈ S, productCost k old q := by linarith only [hI,h0]
    _ ≤ _ := add_le_add hr hs
    _ = _ := by unfold exceptionalBudget; ring

end Wavefront.ExceptionalPairMass
