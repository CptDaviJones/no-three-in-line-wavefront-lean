import Conjectures.NoThreeInLine.DensityGain.JointScanPairTail

namespace Wavefront.JointScan.Mixed.Groups

open Finset Filter Topology
open scoped Classical

private theorem quiet_afterwards {n : ℕ} (ε : ℝ) (m : Point → ℝ)
    (x : Point) (h : List Visit) :
    Paper.breaches n ε m (Paper.criterion n ε m) (⟨x,0,.skipped⟩::h) ↔
      Paper.breaches n ε m (Paper.criterion n ε m) h := by
  classical
  simp [Paper.breaches,Paper.lineTrace,Paper.pairTrace,Paper.pairIncrement]

theorem terminal_breach {n : ℕ} (ε : ℝ) (m : Point → ℝ) (order : List Point) (o : State n)
    (path : Path (Paper.paperRule (Paper.criterion n ε m) m) order (initial n) o)
    (hc : Paper.occurred (Paper.criterion n ε m) o.history) :
    Paper.breaches n ε m (Paper.criterion n ε m) o.history := by
  let P := Paper.criterion n ε m
  let I := fun s : State n => Paper.occurred P s.history → Paper.breaches n ε m P s.history
  have init : I (initial n) := by simp [I,initial,Paper.occurred]
  apply path.invariant init ?_ hc
  intro x s s' he hs
  by_cases earlier : Paper.occurred P s.history
  · have stop := Paper.every_later_trial_skipped P m s earlier x
    cases he with
    | skip => exact fun _ => (quiet_afterwards ε m x _).mpr (hs earlier)
    | failure p hp | success p hp _ =>
      change Paper.paperRule P m s x = some p at hp
      rw [stop] at hp
      contradiction
  · have child (e : Visit) (hit : Paper.occurred P (e::s.history)) :
        Paper.breaches n ε m P (e::s.history) := by
      exact (Paper.criterion_test n ε m e s.history earlier).mp (hit.resolve_right earlier)
    cases he <;> exact child _

/-- Union bound on the actual stopping event, allowing the witnessing
ordered pair or line to depend on the terminal history. -/
theorem cancel_union {n : ℕ} [DecidableEq (State n)] (ε : ℝ) (m : Point → ℝ)
    (order : List Point) (B : ℝ) (hB : 0 ≤ B)
    (line : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b →
      (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
        (fun o => if Paper.lineMass n m a b+1/Real.log n <
          (Paper.lineTrace (Paper.criterion n ε m).H a b o.history).S then (1:ℝ) else 0) ≤ B)
    (pair : ∀ a ∈ board n, ∀ b ∈ board n, a ≠ b →
      (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
        (fun o => if (n:ℝ)^(-ε/2) < Paper.pairTrace (Paper.criterion n ε m) a b o.history then (1:ℝ) else 0) ≤ B) :
    (scan (Paper.paperRule (Paper.criterion n ε m) m) order (initial n)).expect
      (fun o => Paper.cancelIndicator (Paper.criterion n ε m) o.history) ≤ 2*(n:ℝ)^4*B := by
  classical
  let P := Paper.criterion n ε m
  let T := scan (Paper.paperRule P m) order (initial n)
  let D := ((board n) ×ˢ (board n)).filter (fun z => z.1 ≠ z.2)
  let f := fun (o : State n) (p : Point × Point) => if Paper.lineMass n m p.1 p.2+1/Real.log n <
      (Paper.lineTrace P.H p.1 p.2 o.history).S then (1:ℝ) else 0
  let g := fun (o : State n) (p : Point × Point) => if (n:ℝ)^(-ε/2) <
      Paper.pairTrace P p.1 p.2 o.history then (1:ℝ) else 0
  have nonneg (o : State n) (p : Point × Point) : 0 ≤ f o p+g o p := by
    dsimp [f,g]; split_ifs <;> norm_num
  have hpoint (o : State n) (ho : o ∈ T.support id) :
      Paper.cancelIndicator P o.history ≤ ∑ p ∈ D, (f o p + g o p) := by
    by_cases hc : Paper.occurred P o.history
    · obtain ⟨a,ha,b,hb,hne,hit⟩ := terminal_breach ε m order o (path_of_support _ _ _ _ ho) hc
      have hp : (a,b) ∈ D := mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hne⟩
      apply le_trans _ (single_le_sum (s:=D) (fun i _ => nonneg o i) hp)
      rw [Paper.cancelIndicator,ite_eq_left hc]
      rcases hit with h|h
      · simp only [f,g,P,ite_eq_left h]; split <;> norm_num
      · simp only [f,g,P,ite_eq_left h]; split <;> norm_num
    · simp [Paper.cancelIndicator,hc,sum_nonneg fun p _ => nonneg o p]
  calc
    _ ≤ T.expect (fun o => ∑ p ∈ D, (f o p+g o p)) := expect_mono_support T hpoint
    _ = ∑ p ∈ D, (T.expect (fun o => f o p) + T.expect (fun o => g o p)) := by
      rw [Tree.expect_sum]; apply sum_congr rfl; intro p _; exact T.expect_add _ _
    _ ≤ ∑ _p ∈ D, (B+B) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2⟩ := mem_filter.mp hp
      have hx := mem_product.mp h1
      exact add_le_add (line _ hx.1 _ hx.2 h2) (pair _ hx.1 _ hx.2 h2)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have hcard : D.card ≤ n^4 := by
        apply (card_le_card (filter_subset _ _)).trans
        simp [board,pow_succ,mul_assoc]
      have hh := mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ (n:ℝ)^4 by exact_mod_cast hcard)
        (add_nonneg hB hB)
      linarith



/-- Prellberg's Lemma 4 for the concrete profile. For every requested
power, the actual probability of global cancellation is eventually
at most that inverse power of the side, uniformly in the sweep order. -/
theorem cancellation_superpoly {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ j : ℕ in atTop, ∀ order : List Point, (∀ x ∈ order, x ∈ board (6*j)) →
      let n := 6*j
      let m := SweepApplication.weight j
      let P := Paper.criterion n ε m
      (scan (Paper.paperRule P m) order (initial n)).expect
        (fun o => Paper.cancelIndicator P o.history) ≤ (n:ℝ)^(-A) := by
  classical
  have hn : Tendsto (fun j : ℕ => 6*j) atTop atTop := by
    refine tendsto_atTop.2 (fun b => ?_)
    filter_upwards [eventually_ge_atTop b] with j hj
    omega
  have L := hn.eventually (line_failure_superpoly ε (31/10) (A+5) he (by norm_num) (by linarith))
  filter_upwards [L,pair_failure_superpoly he he' (A+5),big_parameters he (by linarith)]
    with j hL hQ hp
  intro order hb
  let n := 6*j
  let m := SweepApplication.weight j
  let β := paperBeta ε n
  let B := (n:ℝ)^(-(A+5))
  have hn' : 2 ≤ (n:ℝ) := by have := hp.ten; exact_mod_cast (show 2≤n by dsimp [n]; omega)
  have hn0 : 0 < (n:ℝ) := by linarith
  have hB : 0 ≤ B := Real.rpow_nonneg hn0.le _
  have bound := cancel_union ε m order B hB (fun a _ b _ hab =>
    hL m hp.small (SweepApplication.weight_nonneg j) a b hab
      (by have := SweepApplication.all_line_mass j (by have := hp.ten; omega) a b hab; linarith)
      order hb β hp.half.1 hp.half.2 le_rfl hp.cap) (fun u hu w hw _ => hQ u hu w hw order hb)
  refine bound.trans ?_
  have hscale : 2*(n:ℝ)^4 ≤ (n:ℝ)^5 := by
    calc
      _ ≤ (n:ℝ)*(n:ℝ)^4 := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by ring
  apply (mul_le_mul_of_nonneg_right hscale hB).trans_eq
  dsimp only [B]
  rw [←Real.rpow_natCast (n:ℝ) 5,←Real.rpow_add hn0]
  congr 1
  push_cast
  ring

end Wavefront.JointScan.Mixed.Groups

