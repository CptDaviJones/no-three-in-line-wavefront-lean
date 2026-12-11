import Conjectures.NoThreeInLine.DensityGain.WavefrontProgress

/-! Shared spatial corner interpolation for the signed angular certificate.
Vertices are ordered lower-left, lower-right, upper-left, upper-right. -/

open Finset MeasureTheory Set
namespace Wavefront.Corners

structure Blend where
  weight : Fin 4 → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

noncomputable def Blend.avg (w : Blend) (v : Fin 4 → ℝ) : ℝ :=
  ∑ i, w.weight i * v i

theorem Blend.mono (w : Blend) {u v : Fin 4 → ℝ} (h : ∀ i, u i ≤ v i) :
    w.avg u ≤ w.avg v :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i))

theorem Blend.const (w : Blend) (c : ℝ) : w.avg (fun _ => c) = c := by
  rw [Blend.avg, ← sum_mul, w.total, one_mul]

theorem Blend.smul (w : Blend) (c : ℝ) (v : Fin 4 → ℝ) :
    w.avg (fun i => c*v i) = c*w.avg v := by
  simp only [Blend.avg, Finset.mul_sum]
  apply sum_congr rfl
  intro i _; ring

theorem Blend.add (w : Blend) (u v : Fin 4 → ℝ) :
    w.avg (fun i => u i+v i) = w.avg u + w.avg v := by simp [Blend.avg, mul_add, sum_add_distrib]

theorem Blend.sum {ι : Type*} (w : Blend) (S : Finset ι) (V : ι → Fin 4 → ℝ) :
    w.avg (fun i => ∑ j ∈ S, V j i) = ∑ j ∈ S, w.avg (V j) := by
  simp only [Blend.avg, Finset.mul_sum]
  exact sum_comm

theorem Blend.jensen_square (w : Blend) (v : Fin 4 → ℝ) :
    (w.avg v)^2 ≤ w.avg (fun i => (v i)^2) := by
  let a := w.avg v
  have hnon := w.mono (u := fun _ => 0) (v := fun i => (v i-a)^2) (fun i => sq_nonneg _)
  rw [w.const] at hnon
  have h : (fun i => (v i-a)^2) = fun i => (v i)^2 + ((-2*a)*v i + a^2) := by
    funext i; ring
  rw [h, w.add, w.add, w.smul, w.const] at hnon
  change a^2 ≤ _
  change 0 ≤ _ + ((-2*a)*a+a^2) at hnon
  linarith

noncomputable def bilinear (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : Blend where
  weight := ![(1-u)*(1-v), u*(1-v), (1-u)*v, u*v]
  nonneg := by
    rcases hu with ⟨hu₀,hu₁⟩
    rcases hv with ⟨hv₀,hv₁⟩
    intro i
    fin_cases i <;> simp <;> apply mul_nonneg <;> linarith
  total := by simp [Fin.sum_univ_succ]; ring

def cornerX (X d : ℝ) : Fin 4 → ℝ := ![X,X+d,X,X+d]
def cornerY (Y d : ℝ) : Fin 4 → ℝ := ![Y,Y,Y+d,Y+d]

theorem bilinear_affine (X Y d u v A B C : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    (bilinear u v hu hv).avg (fun i => A*cornerX X d i + B*cornerY Y d i + C) =
      A*(X+u*d) + B*(Y+v*d) + C := by
  simp [Blend.avg, bilinear, cornerX, cornerY, Fin.sum_univ_succ]
  ring

def min4 (A : Fin 4 → ℝ) : ℝ := min (min (A 0) (A 1)) (min (A 2) (A 3))

theorem min4_le (A : Fin 4 → ℝ) (j : Fin 4) : min4 A ≤ A j := by
  fin_cases j <;> unfold min4 <;> grind

theorem le_min4 {a : ℝ} {A : Fin 4 → ℝ} (h : ∀ j, a ≤ A j) : a ≤ min4 A :=
  le_min (le_min (h 0) (h 1)) (le_min (h 2) (h 3))

noncomputable def vertexJump (δ : ℝ) (pick : Fin 4) (useLower : Bool)
    (hi lo : Fin 4 → Fin 4 → ℝ) (v : Fin 4) : ℝ :=
  if 0 < δ then δ * max 0 (hi pick v)
  else δ * (if useLower then min4 (fun k => lo k v) else 0)

/-- Every fixed choice of the positive-jump branch and of the lower proxy
for a negative jump is valid throughout the box. Numerical minimization
merely improves the resulting bound. -/
theorem signed_jump_major (w : Blend) (δ : ℝ) (pick : Fin 4) (useLower : Bool)
    (A : Fin 4 → ℝ) (av hi lo : Fin 4 → Fin 4 → ℝ) (ha : ∀ k, A k = w.avg (av k))
    (hhi : ∀ k v, av k v ≤ hi k v) (hlo : ∀ k v, lo k v ≤ av k v) :
    δ * max 0 (min4 A) ≤ w.avg (vertexJump δ pick useLower hi lo) := by
  change δ * max 0 (min4 A) ≤ w.avg (fun v =>
    if 0 < δ then δ * max 0 (hi pick v)
    else δ * (if useLower then min4 (fun k => lo k v) else 0))
  by_cases hδ : 0 < δ
  · simp only [ite_eq_left hδ, w.smul]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    apply max_le
    · exact (w.const 0).ge.trans (w.mono (fun _ => le_max_left _ _))
    · apply (min4_le A pick).trans
      rw [ha]
      exact w.mono (fun i => (hhi pick i).trans (le_max_right _ _))
  · simp only [ite_eq_right hδ, w.smul]
    apply mul_le_mul_of_nonpos_left _ (le_of_not_gt hδ)
    cases useLower with
    | false => simp [w.const]
    | true =>
      apply le_trans _ (le_max_right _ _)
      apply le_min4
      intro k
      rw [ha]
      exact w.mono (fun i => (min4_le (fun j => lo j i) k).trans (hlo k i))

/-- One common decision may cap a whole slope bin by the chord bound.
Without that decision Jensen bounds the squared convex average. -/
theorem square_bound (w : Blend) {f C : ℝ} (v : Fin 4 → ℝ) (useCap : Bool)
    (hf : 0 ≤ f) (hc : f ≤ C) (hv : f ≤ w.avg v) :
    f^2 ≤ w.avg (fun z => if useCap then C^2 else (v z)^2) := by
  cases useCap with
  | true => simpa [w.const] using pow_le_pow_left₀ hf hc 2
  | false => exact (pow_le_pow_left₀ hf hv 2).trans (w.jensen_square v)

theorem energy_of_corner_scores (w : Blend) {N M : ℕ} (hn : 0 < N) (hm : 0 < M)
    (f : Fin 2 → ℝ → ℝ) (Z : Fin 2 → Bool → ℕ → Fin 4 → ℕ) (peak : ℕ)
    (hf : ∀ axis, IntervalIntegrable (fun u => (f axis u)^2) volume (-1) 1)
    (hb : ∀ axis neg i, i < N → ∀ u ∈ Ioo ((i : ℝ)/N) (((i:ℝ)+1)/N),
      0 ≤ f axis (Angular.signedSlope neg u) ∧
      (10*M*f axis (Angular.signedSlope neg u))^2 ≤ w.avg (fun v => Z axis neg i v))
    (hscore : ∀ v, (∑ axis, ∑ neg, ∑ i ∈ range N, Z axis neg i v) ≤ N*peak) :
    Angular.angularEnergy f ≤ (peak:ℝ)/(100*M^2) := by
  let S axis neg i := w.avg (fun v => (Z axis neg i v : ℝ))
  have hnR : (0:ℝ) < N := by exact_mod_cast hn
  have hmR : (0:ℝ) < M := by exact_mod_cast hm
  have hnn axis neg i : 0 ≤ S axis neg i := by
    rw [← w.const 0]
    exact w.mono (fun v => Nat.cast_nonneg _)
  have hbound axis neg i (hi : i < N) u (hu : u ∈ Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N)) :
      0 ≤ f axis (Angular.signedSlope neg u) ∧
      f axis (Angular.signedSlope neg u) ≤ Real.sqrt (S axis neg i)/(10*(M:ℝ)) := by
    obtain ⟨hpos,h⟩ := hb axis neg i hi u hu
    refine ⟨hpos, (le_div_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm]
    exact (Real.le_sqrt (by positivity) (hnn axis neg i)).mpr h
  have integ := Angular.energy_le_bins hn f _ hf hbound
  have hsum : (∑ axis, ∑ neg, ∑ i ∈ range N, S axis neg i) ≤ (N:ℝ)*peak := by
    calc
      _ = w.avg (fun v => ∑ axis, ∑ neg, ∑ i ∈ range N, (Z axis neg i v:ℝ)) := by
        simp only [w.sum, S]
      _ ≤ w.avg (fun _ => (N:ℝ)*peak) := w.mono (fun v => by exact_mod_cast hscore v)
      _ = _ := w.const _
  simp only [div_pow, Real.sq_sqrt (hnn _ _ _), ← Finset.sum_div] at integ
  apply integ.trans
  calc
    _ ≤ ((N:ℝ)*peak)/(10*(M:ℝ))^2 / (N:ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum (by positivity)) hnR.le
    _ = _ := by field_simp; ring

end Wavefront.Corners
