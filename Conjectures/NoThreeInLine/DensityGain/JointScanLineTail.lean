import Conjectures.NoThreeInLine.DensityGain.JointScanLemmaThree

namespace Wavefront.JointScan.Mixed

open Finset Filter Topology
open scoped Classical

private theorem log_six_decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n : ℕ => Real.log (n:ℝ)^6 * (n:ℝ)^(-d)) atTop (𝓝 0) := by
  have H := (isLittleO_log_rpow_rpow_atTop (6:ℝ) hd).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  change Real.log (n:ℝ)^(6:ℝ) / (n:ℝ)^d = _
  rw [Real.rpow_neg (Nat.cast_nonneg _), ← Real.rpow_natCast]
  rfl

private theorem choose_two_bound (j : ℕ) : (j.choose 2 : ℝ) ≤ (j:ℝ)^2 := by
  exact_mod_cast (show j.choose 2 ≤ j^2 by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left j (Nat.sub_le _ _)))

private theorem small_ratio {L M j β : ℝ} (hL : 1 ≤ L) (hM : 0 ≤ M ∧ M ≤ 2)
    (hj : 0 ≤ j) (hβ : 0 ≤ β) (hsmall : 4*j*β*L ≤ 1) :
    0 ≤ (M+j*(2*β))/(M+1/L) ∧ (M+j*(2*β))/(M+1/L) ≤ Real.exp (-(1/(6*L))) := by
  have hLp : 0 < L := by linarith
  have hM0 := hM.1
  have ht : 0 < M+1/L := by positivity
  have hstep : j*(2*β) ≤ 1/(2*L) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have ht3 : M+1/L ≤ 3 := by
    have := (div_le_one hLp).mpr hL
    linarith [hM.2]
  have hgap : (1/(6*L))*(M+1/L) ≤ 1/(2*L) := by
    calc
      _ ≤ (1/(6*L))*3 := mul_le_mul_of_nonneg_left ht3 (by positivity)
      _ = _ := by field_simp; ring
  refine ⟨div_nonneg (by positivity) ht.le,le_trans ?_ (Real.add_one_le_exp (-(1/(6*L))))⟩
  apply (div_le_iff₀ ht).mpr
  have htwo : 1/L = 2*(1/(2*L)) := by field_simp
  nlinarith only [hgap,hstep,htwo]

private theorem powers_scale {L M d β A : ℝ} (hA : 0 ≤ A) (hL : 1 ≤ L)
    (hLA : 6*(A+1) ≤ L) (hM : 0 ≤ M ∧ M ≤ 2)
    (hδ : 0 ≤ d) (hβ : 0 ≤ β) (hcost : L^6*(d+β) ≤ 1/128) :
    let k := ⌈L^3⌉₊
    Real.exp (4*((2*k).choose 2 : ℝ)*(d+β))*((M+(2*k:ℕ)*(2*β))/(M+1/L))^(2*k) ≤
      Real.exp (L * (-A)) := by
  let k := ⌈L^3⌉₊
  let j := 2*k
  change Real.exp (4*(j.choose 2 : ℝ)*(d+β))*((M+(j:ℝ)*(2*β))/(M+1/L))^j ≤ _
  have hLp : 0 < L := by linarith
  have hcube : 1 ≤ L^3 := one_le_pow₀ hL
  have hk₁ : L^3 ≤ (k:ℝ) := Nat.le_ceil _
  have hk₂ : (k:ℝ) < L^3+1 := Nat.ceil_lt_add_one (by positivity)
  have hj : 2*L^3 ≤ (j:ℝ) ∧ (j:ℝ) ≤ 4*L^3 := by
    simp only [j,Nat.cast_mul,Nat.cast_ofNat]; constructor <;> linarith
  have hδβ := add_nonneg hδ hβ
  have hj2 : (j:ℝ)^2 ≤ (4*L^3)^2 := by gcongr; exact hj.2
  have hcoeff : 4*(j.choose 2:ℝ)*(d+β) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right ((choose_two_bound j).trans hj2) hδβ
    nlinarith only [h,hcost]
  have hL₄ : L^4 ≤ L^6 := pow_le_pow_right₀ hL (by omega)
  have hcβ : L^4*β ≤ 1/128 :=
    (mul_le_mul hL₄ (le_add_of_nonneg_left hδ) hβ (by positivity)).trans hcost
  have hsmall : 4*(j:ℝ)*β*L ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hj.2 (mul_nonneg hβ hLp.le)
    nlinarith only [h,hcβ]
  have hratio := small_ratio hL hM (Nat.cast_nonneg j) hβ hsmall
  have hpow := pow_le_pow_left₀ hratio.1 hratio.2 j
  rw [←Real.exp_nat_mul] at hpow
  have hscale : 1 + (j:ℝ)*(-(1/(6*L))) ≤ L*(-A) := by
    have hlarge := mul_le_mul_of_nonneg_right hLA (show 0 ≤ L^2 by positivity)
    have hlinear := mul_nonneg (sub_nonneg.mpr hL) hLp.le
    have hdivide : 1+A*L ≤ (j:ℝ)/(6*L) := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith only [hj.1,hlarge,hlinear,hcube]
    calc
      _ = 1 - (j:ℝ)/(6*L) := by ring
      _ ≤ _ := by linarith
  calc
    _ ≤ Real.exp 1 * Real.exp ((j:ℝ)*(-(1/(6*L)))) :=
      mul_le_mul (Real.exp_le_exp.mpr hcoeff) hpow (pow_nonneg hratio.1 _) (Real.exp_pos _).le
    _ ≤ _ := by rw [←Real.exp_add]; exact Real.exp_le_exp.mpr hscale




/-- Uniform superpolynomial probability of exceeding a single line's
cancellation threshold. The threshold on n depends only on ε, C and A,
and the law may vary arbitrarily with n subject to its deterministic
site-probability and line-mass limits. -/
theorem line_failure_superpoly (ε C A : ℝ) (he : 0 < ε) (_hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : Point → ℝ)
      (_ : Paper.Small (Paper.criterion n ε m) m n) (_ : ∀ i, 0 ≤ m i)
      (a b : Point) (_ : a ≠ b) (_ : Paper.lineMass n m a b ≤ 2)
      (order : List Point) (_ : ∀ x ∈ order, x ∈ board n)
      (β : ℝ) (_ : 0 ≤ β) (_ : β ≤ 1/2) (_ : β ≤ C*(n:ℝ)^(-ε))
      (_ : ∀ x ∈ board n, m x*(Paper.criterion n ε m).limit ≤ β),
      (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
        (fun o => if Paper.lineMass n m a b + 1/Real.log n <
          (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S then (1:ℝ) else 0) ≤
        (n:ℝ)^(-A) := by
  classical
  have hn := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd := log_six_decay (show 0 < ε/2 by linarith)
  have he' := (log_six_decay he).const_mul C
  have hboth := hd.add he'
  have hc : ∀ᶠ n : ℕ in atTop, Real.log (n:ℝ)^6 * (n:ℝ)^(-(ε/2)) +
        C*(Real.log (n:ℝ)^6*(n:ℝ)^(-ε)) < 1/128 :=
    hboth.eventually_lt_const (by norm_num)
  filter_upwards [hn.eventually_ge_atTop 1,hn.eventually_ge_atTop (6*(A+1)),hc,
    eventually_gt_atTop (0:ℕ)] with n hL hLA hc hn
  change 1 ≤ Real.log (n:ℝ) at hL
  change 6*(A+1) ≤ Real.log (n:ℝ) at hLA
  intro m small hm a b hab hm2 order hb β hβ hh hu hcap
  let L := Real.log (n:ℝ)
  let M := Paper.lineMass n m a b
  have hm0 : 0 ≤ M := sum_nonneg fun i _ => hm i
  have hcost : L^6 * ((n:ℝ)^(-ε/2)+β) ≤ 1/128 := by
    have hu' := mul_le_mul_of_nonneg_left hu (show 0 ≤ L^6 by positivity)
    dsimp [L] at hu' ⊢
    rw [neg_div]
    nlinarith only [hc,hu']
  have ht : 0 < M+1/L := by
    have hpos : 0 < L := by linarith
    positivity
  have h := lineTrace_tail ε m small hm a b hab order hb β hβ hh hcap ⌈L^3⌉₊ (M+1/L) ht
  apply h.trans
  refine (powers_scale hA hL hLA ⟨hm0,hm2⟩ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hβ hcost).trans_eq ?_
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]

end Wavefront.JointScan.Mixed


