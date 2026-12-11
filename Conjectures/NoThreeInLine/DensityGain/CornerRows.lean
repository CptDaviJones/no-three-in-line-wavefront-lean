import Conjectures.NoThreeInLine.DensityGain.FastCornerScore

/-! A common linear crossing test eliminates the remaining strip rows whose
four corner tails vanish. It handles the horizontal bin endpoint separately. -/
namespace Wavefront.CornerScore

open IntegerRay

def maximum (p : Four ℤ) : ℤ := max (max p.ll p.lr) (max p.ul p.ur)

private theorem minimum_le_get (p : Four ℤ) (v : Fin 4) : minimum p ≤ p.get v := by
  fin_cases v <;> simp [minimum,Four.get]

private theorem get_le_maximum (p : Four ℤ) (v : Fin 4) : p.get v ≤ maximum p := by
  fin_cases v <;> simp [maximum,Four.get]

private theorem le_minimum {R : ℤ} {p : Four ℤ} (h : ∀ v, R ≤ p.get v) : R ≤ minimum p :=
  le_min (le_min (h 0) (h 1)) (le_min (h 2) (h 3))

private theorem floor_le_ceil_int (u d : ℤ) (hd : 0 < d) : u/d ≤ ceilDiv u d := by
  have hl := (Int.le_ediv_iff_mul_le hd).mp (le_rfl : u/d ≤ u/d)
  have hh := (Int.le_ediv_iff_mul_le hd).mp (le_rfl : (-u)/d ≤ (-u)/d)
  by_contra hn
  unfold ceilDiv at hn
  have hp : 0 < u/d + (-u)/d := by omega
  have hm := mul_pos hp hd
  rw [add_mul] at hm
  omega

def beyondCross (p : Setup) (N a i j : ℕ) : Bool :=
  let R : ℤ := (i+1)*Q
  let d := R-minimum p.xs
  decide (R ≤ M ∧ 0 ≤ d ∧ d*(a+1) ≤ (N:ℤ)*(j*(Q:ℤ)-maximum p.ys))

theorem beyondCross_sound (p : Setup) (N a i j : ℕ) (h : beyondCross p N a i j = true) :
    ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j true) ∧
      ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j false) := by
  let R : ℤ := (i+1)*Q
  let D := R-minimum p.xs
  obtain ⟨hb,hd,hbeyond⟩ : R ≤ M ∧ 0 ≤ D ∧ D*(a+1) ≤ (N:ℤ)*(j*(Q:ℤ)-maximum p.ys) :=
    of_decide_eq_true h
  have hnum (v : Fin 4) : D*(a+1) ≤ (N:ℤ)*(j*(Q:ℤ)-p.ys.get v) :=
    hbeyond.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (get_le_maximum _ _) _) (by positivity))
  have hwidth (v : Fin 4) : R-p.xs.get v ≤ D := sub_le_sub_left (minimum_le_get _ _) _
  constructor
  · apply le_minimum
    intro v
    simp only [crossingVec,ite_true,Four.get_zip,Four.get_map]
    apply (sub_le_iff_le_add').1
    apply (Int.le_ediv_iff_mul_le (by positivity : 0 < (a:ℤ)+1)).2
    exact (mul_le_mul_of_nonneg_right (hwidth v) (by positivity)).trans (hnum v)
  · apply le_minimum
    intro v
    by_cases ha : a = 0
    · simpa only [crossingVec,Bool.false_eq_true,ite_false,ite_eq_left ha,Four.get_fill] using hb
    · simp only [crossingVec,Bool.false_eq_true,ite_false,ite_eq_right ha,Four.get_zip,Four.get_map]
      apply (sub_le_iff_le_add').1
      have hapos : 0 < (a:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ha
      apply le_trans _ (floor_le_ceil_int _ _ hapos)
      apply (Int.le_ediv_iff_mul_le hapos).2
      exact (mul_le_mul_of_nonneg_right (hwidth v) hapos.le).trans
        ((mul_le_mul_of_nonneg_left (by omega : (a:ℤ) ≤ (a:ℤ)+1) hd).trans (hnum v))

def shortJump (p : Setup) (N a i j : ℕ) (r s : Bool) : Four ℤ :=
  if j ≠ p.firstRow ∧ beyondCross p N a i j then Four.fill 0 else jumpVec p N a i j r s

theorem shortJump_eq (p : Setup) (N a i j : ℕ) (r s : Bool) :
    shortJump p N a i j r s = jumpVec p N a i j r s := by
  unfold shortJump
  split
  · rename_i h
    have hc := beyondCross_sound p N a i j h.2
    exact (jumpVec_zero_cross p N a i j r s h.1 hc.1 hc.2).symm
  · rfl

def shortRay (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Four ℤ :=
  let p := setup B N a axis r s
  fourSum (fun i => if ((i:ℤ)+1)*Q ≤ columnThreshold p then Four.fill 0 else
    fourSum (fun j => shortJump p N a i j r s) p.firstRow (7-p.firstRow)) 0 6

theorem shortRay_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) :
    shortRay B N a axis r s = rayVec B N a axis r s := by
  rw [← fastRayVec_eq]
  simp only [shortRay,fastRayVec,shortJump_eq]

def shortSquare (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : Four ℕ :=
  let z := (shortRay B N a axis false neg).add (shortRay B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs ^ 2)
  let cap := (31 * M) ^ 2
  if 4 * cap < sq.sum then Four.fill cap else sq

theorem shortSquare_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) :
    shortSquare B N a axis neg = squareVec B N a axis neg := by
  simp only [shortSquare,squareVec,shortRay_eq]

def shortBlock (B : IntegerRay.Box) (N lo len : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => shortSquare B N a axis neg) lo len
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

theorem shortBlock_eq (B : IntegerRay.Box) (N lo len : ℕ) :
    shortBlock B N lo len = block B N lo len := by
  simp only [shortBlock,block,shortSquare_eq]

end Wavefront.CornerScore
