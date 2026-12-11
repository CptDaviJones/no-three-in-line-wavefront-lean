import Conjectures.NoThreeInLine.DensityGain.JointScanPairMoment
import Conjectures.NoThreeInLine.DensityGain.PencilBudget
import Conjectures.NoThreeInLine.DensityGain.JointScanLineTail

namespace Wavefront.JointScan.Mixed.Groups

open Finset Filter Topology
open scoped Classical

noncomputable def paperBeta (ε : ℝ) (n : ℕ) : ℝ := (31/10)*(n:ℝ)^(-ε)

noncomputable def extensionConstant (K : ℕ) : ℝ :=
  ((K:ℝ)+7)^2*((31/10)*K+(31/10)*Paper.Pencils.overlapConstant (2*K))

theorem extensionConstant_nonneg (K : ℕ) : 0 ≤ extensionConstant K := by
  unfold extensionConstant Paper.Pencils.overlapConstant
  positivity

theorem extensionBudget_le {ε : ℝ} (he : ε ≤ 1/10) (K n : ℕ) (hn : 0 < n) :
    extensionBudget K (paperBeta ε n) n ≤ extensionConstant K * (n:ℝ)^(-ε) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_of_exponent_le hn' (show -(1/10:ℝ) ≤ -ε by linarith)
  have hc : 0 ≤ (31/10:ℝ)*Paper.Pencils.overlapConstant (2*K) := by
    unfold Paper.Pencils.overlapConstant; positivity
  unfold extensionBudget paperBeta extensionConstant
  calc
    _ ≤ ((K:ℝ)+7)^2 * ((31/10)*(n:ℝ)^(-ε)*K +
        (31/10)*Paper.Pencils.overlapConstant (2*K)*(n:ℝ)^(-ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h hc)) (by positivity)
    _ = _ := by ring

/-- All deterministic capacity and probability hypotheses of the
mixed-moment estimate on the actual 6k board, for every sufficiently
large k. The limit controls normalized Bernoulli chances. -/
structure Parameters (ε : ℝ) (j : ℕ) : Prop where
  ten : 10 ≤ j
  small : Paper.Small (Paper.criterion (6*j) ε (SweepApplication.weight j)) (SweepApplication.weight j) (6*j)
  half : 0 ≤ paperBeta ε (6*j) ∧ paperBeta ε (6*j) ≤ 1/2
  cap : ∀ i ∈ board (6*j), SweepApplication.weight j i *
    (Paper.criterion (6*j) ε (SweepApplication.weight j)).limit ≤ paperBeta ε (6*j)
  tol : ((6*j:ℕ):ℝ)^(-ε/2) ≤ 1
  line0 : ∀ v w : Point, 0 ≤ Paper.lineMass (6*j) (SweepApplication.weight j) v w + 1/Real.log (6*j:ℕ)
  short : ∀ v w : Point, v ≠ w → Paper.lineHeight v w ≤ 3 →
    Paper.lineMass (6*j) (SweepApplication.weight j) v w + 1/Real.log (6*j:ℕ) ≤ 2-1/200
  long : ∀ v w : Point, v ≠ w → 3 < Paper.lineHeight v w →
    Paper.lineMass (6*j) (SweepApplication.weight j) v w + 1/Real.log (6*j:ℕ) ≤ 1-1/200

theorem big_parameters {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ j : ℕ in atTop, Parameters ε j := by
  have hn : Tendsto (fun j : ℕ => ((6*j:ℕ):ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<6)
  have hlim := (tendsto_rpow_neg_atTop he).comp hn
  have hlim' := (tendsto_rpow_atTop (show 0 < 1-ε by linarith)).comp hn
  have hb := (hlim.const_mul (31/10:ℝ)).eventually_lt_const (show (31/10:ℝ)*0 < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (10:ℕ),hb,hlim'.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 200] with j hj hβ hK hlog
  let n := 6*j
  let m := SweepApplication.weight j
  let P := Paper.criterion n ε m
  have hj0 : 0 < j := by omega
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by dsimp [n]; omega)
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1≤n by dsimp [n]; omega)
  change 1 < (n:ℝ)^(1-ε) at hK
  change 200 ≤ Real.log (n:ℝ) at hlog
  change paperBeta ε n < 1/2 at hβ
  have pK : P.limit = (n:ℝ)^(1-ε) := rfl
  have scaled (x : Point) : m x * P.limit ≤ paperBeta ε n := by
    have hc : m x ≤ (31/10)/(n:ℝ) := by
      simpa [n,m] using SweepApplication.sharp_weight_cap j x
    apply (mul_le_mul_of_nonneg_right hc (by rw [pK]; positivity)).trans_eq
    have hc' : (n:ℝ)^(1-ε) = (n:ℝ)*(n:ℝ)^(-ε) := by
      rw [sub_eq_add_neg,Real.rpow_add hn0,Real.rpow_one]
    rw [pK,hc',paperBeta]
    field_simp
  have hln : 0 ≤ 1/Real.log (n:ℝ) ∧ 1/Real.log (n:ℝ) ≤ 1/200 := by
    have := div_le_div_of_nonneg_left (show 0 ≤ (1:ℝ) by norm_num) (by norm_num : (0:ℝ)<200) hlog
    exact ⟨div_nonneg zero_le_one (by linarith),this⟩
  refine ⟨hj,⟨hK,fun x _ => ⟨SweepApplication.weight_nonneg j x,(scaled x).trans_lt (by linarith)⟩⟩,
    ⟨by unfold paperBeta; positivity,hβ.le⟩,fun i _ => scaled i,?_,?_,?_,?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
  · intro v w
    exact add_nonneg (sum_nonneg fun i _ => SweepApplication.weight_nonneg j i) hln.1
  · intro v w h _
    have hmass := SweepApplication.all_line_mass j hj0 v w h
    change Paper.lineMass (6*j) _ v w + 1/Real.log (n:ℝ) ≤ _
    linarith [hln.2]
  · intro v w h hl
    have hmass := SweepApplication.long_line_mass j hj v w h hl
    change Paper.lineMass (6*j) _ v w + 1/Real.log (n:ℝ) ≤ _
    linarith [hln.2]

noncomputable def pairTailConstant (r : ℕ) : ℝ :=
  Real.exp (4*((3*r).choose 2:ℝ)*(2+6/(1/200))) * (extensionConstant (3*r))^r

/-- Cancellation-test bound at any fixed moment order, uniform in the
two roots and in the sweep order, on the concrete density-gain profile. -/
theorem concrete_pair_tail {ε : ℝ} (he : ε ≤ 1/10) (j : ℕ) (h : Parameters ε j)
    (u w : Point) (hu : u ∈ board (6*j)) (hw : w ∈ board (6*j))
    (order : List Point) (hb : ∀ x ∈ order, x ∈ board (6*j)) (r : ℕ) :
    let n := 6*j
    let m := SweepApplication.weight j
    let P := Paper.criterion n ε m
    (scan (Paper.paperRule P m) order (initial n)).expect
      (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace P u w o.history then (1:ℝ) else 0) ≤
      pairTailConstant r * (n:ℝ)^(-ε*r/2) := by
  classical
  let n := 6*j
  let m := SweepApplication.weight j
  let P := Paper.criterion n ε m
  let β := paperBeta ε n
  let T := scan (Paper.paperRule P m) order (initial n)
  let d := (n:ℝ)^(-ε/2)
  have hn : 0 < n := by have := h.ten; dsimp [n]; omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < d := Real.rpow_pos_of_pos hn' _
  have g : 0 ≤ extensionConstant (3*r)*(n:ℝ)^(-ε) := mul_nonneg (extensionConstant_nonneg _) (by positivity)
  have high := pair_moment ε m h.small (SweepApplication.weight_nonneg j) order hb β (1/200) h.half
    (by norm_num) h.cap h.tol (fun v _ w _ _ => h.line0 v w) (fun v _ w _ => h.short v w)
    (fun v _ w _ => h.long v w) u w r g (fun old _ hcard =>
      (extension_cost_power (by have := h.ten; omega) u w hu hw β h.half.1 (3*r) old hcard).trans
        (extensionBudget_le he (3*r) n hn))
  have prob := probability_le T (fun o => d < Paper.pairTrace P u w o.history)
    (fun o => (Paper.pairTrace P u w o.history)^r) (pow_pos hd r)
    (fun o ho => pow_nonneg (trace_nonneg P u w o.history (Paper.path_half h.small.1
      (fun x hx => ⟨SweepApplication.weight_nonneg j x,(h.cap x hx).trans h.half.2⟩)
      (path_of_support (Paper.paperRule P m) order (initial n) o ho) hb (by simp [initial,Paper.Half]))) _)
    (fun _ _ hh => pow_le_pow_left₀ hd.le hh.le _) high
  refine prob.trans_eq ?_
  unfold pairTailConstant
  dsimp only [d]
  rw [mul_pow,←Real.rpow_natCast ((n:ℝ)^(-ε)),←Real.rpow_natCast ((n:ℝ)^(-ε/2)),
    ←Real.rpow_mul hn'.le,←Real.rpow_mul hn'.le]
  have hdiv : (n:ℝ)^(-ε*(r:ℝ))/(n:ℝ)^(-ε/2*(r:ℝ)) = (n:ℝ)^(-ε*(r:ℝ)/2) := by
    rw [←Real.rpow_sub hn']; congr 1; ring
  change _ = _ * (n:ℝ)^(-ε*(r:ℝ)/2)
  rw [←hdiv]
  ring



/-- Uniform superpolynomial failure probability for the off-line
pair test of the actual wavefront process. -/
theorem pair_failure_superpoly {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ u ∈ board (6*j), ∀ w ∈ board (6*j),
      ∀ order : List Point, (∀ x ∈ order, x ∈ board (6*j)) →
      let n := 6*j
      let m := SweepApplication.weight j
      let P := Paper.criterion n ε m
      (scan (Paper.paperRule P m) order (initial n)).expect
        (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace P u w o.history then (1:ℝ) else 0) ≤
          (n:ℝ)^(-A) := by
  obtain ⟨r,hr⟩ := exists_nat_ge ((2*(A+1))/ε)
  have heA : 1 + (-ε*r/2) ≤ -A := by
    have := (div_le_iff₀ he).mp hr
    linarith
  have hn : Tendsto (fun j : ℕ => ((6*j:ℕ):ℝ)) atTop atTop := by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<6)
  filter_upwards [big_parameters he (by linarith),hn.eventually_ge_atTop (pairTailConstant r)] with j h hC
  intro u hu w hw order hb
  let n := 6*j
  have hn1 : 1 ≤ (n:ℝ) := by have := h.ten; exact_mod_cast (show 1≤n by dsimp [n]; omega)
  apply (concrete_pair_tail he' j h u w hu hw order hb r).trans
  calc
    _ ≤ (n:ℝ)*(n:ℝ)^(-ε*r/2) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (n:ℝ)^(1+(-ε*r/2)) := by rw [Real.rpow_add (by linarith : 0 < (n:ℝ)),Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn1 heA

end Wavefront.JointScan.Mixed.Groups

