import Conjectures.NoThreeInLine.DensityGain.IntegerRay

/-! Soundness of symmetry pruning and closed spatial subdivision for the
finite certificate in Prellberg, arXiv:2612.12629v1, Appendix A. -/

namespace Wavefront.BoxCover

structure Box where
  level : ℕ
  ix : ℕ
  iy : ℕ
  deriving DecidableEq, Repr

def resolution (b : Box) : ℕ := 6 * 2^b.level

def cellContains (N i : ℕ) (u : ℝ) : Prop :=
  (i : ℝ) ≤ (N : ℝ)*u ∧ (N : ℝ)*u ≤ (i : ℝ)+1

theorem cellContains_iff {N i : ℕ} (hN : 0 < N) (u : ℝ) :
    cellContains N i u ↔ (i:ℝ)/N ≤ u ∧ u ≤ ((i:ℝ)+1)/N := by
  have hr : 0 < (N:ℝ) := by exact_mod_cast hN
  simp only [cellContains, div_le_iff₀ hr, le_div_iff₀ hr, mul_comm (N:ℝ) u]

def contains (b : Box) (x y : ℝ) : Prop :=
  cellContains (resolution b) b.ix x ∧ cellContains (resolution b) b.iy y

def onBoard (b : Box) : Prop := b.ix < resolution b ∧ b.iy < resolution b

def root (i j : Fin 6) : Box := ⟨0,i.val,j.val⟩

def child (b : Box) (a c : Fin 2) : Box :=
  ⟨b.level+1, 2*b.ix+a.val, 2*b.iy+c.val⟩

private theorem resolution_child (b : Box) (a c : Fin 2) :
    resolution (child b a c) = 2*resolution b := by
  simp [child, resolution, pow_succ]
  ring

private theorem child_onBoard {b : Box} (hb : onBoard b) (a c : Fin 2) :
    onBoard (child b a c) := by
  have ha := a.isLt
  have hc := c.isLt
  rcases hb with ⟨hl,hr⟩
  unfold onBoard
  rw [resolution_child]
  change 2*b.ix+a.val < 2*resolution b ∧ 2*b.iy+c.val < 2*resolution b
  omega

/-- Every closed uniform partition covers both endpoints. Clamping at the
right endpoint gives a canonical monotone choice, including grid vertices. -/
noncomputable def bin (N : ℕ) (hN : 0 < N) (u : ℝ) : Fin N :=
  ⟨min (N-1) ⌊(N:ℝ)*u⌋₊, lt_of_le_of_lt (min_le_left ..) (by omega)⟩

theorem bin_mono (N : ℕ) (hN : 0 < N) : Monotone (bin N hN) := by
  intro x y hxy
  change min (N-1) ⌊(N:ℝ)*x⌋₊ ≤ min (N-1) ⌊(N:ℝ)*y⌋₊
  exact min_le_min_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity)))

theorem bin_contains (N : ℕ) (hN : 0 < N) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    cellContains N (bin N hN u) u := by
  have hl := Nat.floor_le (show 0 ≤ (N:ℝ)*u by exact mul_nonneg (by positivity) hu.1)
  have hh := Nat.lt_floor_add_one ((N:ℝ)*u)
  have he : (((N-1:ℕ):ℝ)+1) = (N:ℝ) := by
    exact_mod_cast (show N-1+1 = N by omega)
  have hu' : (N:ℝ)*u ≤ (N:ℝ) := by simpa using mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ (N:ℝ))
  change cellContains N (min (N-1) ⌊(N:ℝ)*u⌋₊) u
  unfold cellContains
  by_cases h : ⌊(N:ℝ)*u⌋₊ ≤ N-1
  · rw [min_eq_right h]
    exact ⟨hl,hh.le⟩
  · rw [min_eq_left (le_of_not_ge h)]
    constructor
    · exact (Nat.cast_le.mpr (le_of_not_ge h)).trans hl
    · simpa only [he] using hu'

/-- The midpoint goes to the lower child. Adjacent closed children share
that boundary, and equal coordinates always get the same choice. -/
noncomputable def half (N i : ℕ) (x : ℝ) : Fin 2 :=
  if 2*(N:ℝ)*x ≤ 2*(i:ℝ)+1 then 0 else 1

private theorem half_contains {N i : ℕ} {x : ℝ} (h : cellContains N i x) :
    cellContains (2*N) (2*i+(half N i x).val) x := by
  obtain ⟨hl,hu⟩ := h
  unfold cellContains half
  split_ifs with hc <;> push_cast <;> norm_num <;> constructor <;> linarith

private theorem half_mono (N i : ℕ) : Monotone (half N i) := by
  intro x y hxy
  have h := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 2*(N:ℝ) by positivity)
  unfold half
  split_ifs <;> first | decide | linarith

private theorem pick_child (b : Box) {x y : ℝ} (hxy : x ≤ y) (o : b.ix ≤ b.iy)
    (h : contains b x y) :
    ∃ a c : Fin 2, (child b a c).ix ≤ (child b a c).iy ∧ contains (child b a c) x y := by
  let a := half (resolution b) b.ix x
  let c := half (resolution b) b.iy y
  refine ⟨a,c,?_,?_⟩
  · change 2*b.ix+a.val ≤ 2*b.iy+c.val
    rcases lt_or_eq_of_le o with ho | ho
    · have ha := a.isLt
      omega
    · have he : a.val ≤ c.val := by simpa [a,c,ho] using (half_mono (resolution b) b.iy hxy)
      omega
  · change cellContains (resolution (child b a c)) _ _ ∧ cellContains (resolution (child b a c)) _ _
    rw [resolution_child]
    exact ⟨half_contains h.1, half_contains h.2⟩

/-- A Boolean leaf test is tried first. An unresolved terminal box rejects.
The branch below the diagonal is skipped exactly as in the published loop. -/
def check (leaf : Box → Bool) : ℕ → Box → Bool
  | 0, b => if b.iy < b.ix then true else leaf b
  | fuel+1, b => if b.iy < b.ix then true else if leaf b then true else
      decide (∀ a c : Fin 2, check leaf fuel (child b a c) = true)

def checkRoots (leaf : Box → Bool) (fuel : ℕ) : Bool :=
  decide (∀ i j : Fin 6, check leaf fuel (root i j) = true)

/-- Assemble certificates bottom-up without unfolding any child score twice. -/
theorem check_of_leaf {leaf : Box → Bool} {b : Box} (h : leaf b = true) (depth : ℕ) :
    check leaf depth b = true := by cases depth <;> simp [check, h]

theorem check_of_children {leaf : Box → Bool} {b : Box} {depth : ℕ}
    (h : ∀ a c : Fin 2, check leaf depth (child b a c) = true) :
    check leaf (depth+1) b = true := by
  by_cases hLeaf : leaf b = true <;> simp [check, hLeaf, h]

theorem check_of_pruning {leaf : Box → Bool} {b : Box} (h : b.iy < b.ix) (depth : ℕ) :
    check leaf depth b = true := by cases depth <;> simp [check, h]

theorem check_sound {leaf : Box → Bool} {P : ℝ → ℝ → Prop}
    (leaf_sound : ∀ b, onBoard b → b.ix ≤ b.iy → leaf b = true →
      ∀ x y, x ≤ y → contains b x y → P x y)
    (fuel : ℕ) (b : Box) (hc : check leaf fuel b = true) {x y : ℝ}
    (hxy : x ≤ y) (hb : onBoard b) (ho : b.ix ≤ b.iy) (h : contains b x y) : P x y := by
  induction fuel generalizing b with
  | zero =>
    exact leaf_sound b hb ho (by simpa [check, not_lt_of_ge ho] using hc) x y hxy h
  | succ fuel ih =>
    by_cases hLeaf : leaf b = true
    · exact leaf_sound b hb ho hLeaf x y hxy h
    · have halls : ∀ a c : Fin 2, check leaf fuel (child b a c) = true := by
        simpa [check, not_lt_of_ge ho, hLeaf] using hc
      obtain ⟨a,c,ho',h'⟩ := pick_child b hxy ho h
      exact ih (child b a c) (halls a c) (child_onBoard hb a c) ho' h'

theorem upper_triangle_sound {leaf : Box → Bool} {P : ℝ → ℝ → Prop}
    (leaf_sound : ∀ b, onBoard b → b.ix ≤ b.iy → leaf b = true →
      ∀ x y, x ≤ y → contains b x y → P x y)
    {fuel : ℕ} (hc : checkRoots leaf fuel = true) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) : P x y := by
  let i := bin 6 (by norm_num) x
  let j := bin 6 (by norm_num) y
  have hroots : ∀ i j : Fin 6, check leaf fuel (root i j) = true := of_decide_eq_true hc
  exact check_sound leaf_sound fuel (root i j) (hroots i j) hxy ⟨i.isLt,j.isLt⟩
    (bin_mono 6 (by norm_num) hxy) ⟨bin_contains 6 (by norm_num) hx, bin_contains 6 (by norm_num) hy⟩

theorem full_square_sound {leaf : Box → Bool} {P : ℝ → ℝ → Prop}
    (leaf_sound : ∀ b, onBoard b → b.ix ≤ b.iy → leaf b = true →
      ∀ x y, x ≤ y → contains b x y → P x y)
    (swap : ∀ x y, P x y → P y x) {fuel : ℕ} (hc : checkRoots leaf fuel = true)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : P x y := by
  rcases le_total x y with hxy | hyx
  · exact upper_triangle_sound leaf_sound hc hx hy hxy
  · exact swap y x (upper_triangle_sound leaf_sound hc hy hx hyx)

def slopeCount (b : Box) : ℕ := 16 * 2^b.level

def checkBins (accept : Box → ℕ → Bool) (b : Box) : Bool :=
  decide (∀ j : Fin (slopeCount b), accept b j.val = true)

theorem slope_bins_sound {accept : Box → ℕ → Bool} {P : ℝ → Prop} (b : Box)
    (hc : checkBins accept b = true)
    (hs : ∀ j : Fin (slopeCount b), accept b j.val = true →
      ∀ m, cellContains (slopeCount b) j.val m → P m)
    {m : ℝ} (hm : m ∈ Set.Icc 0 1) : P m := by
  have hN : 0 < slopeCount b := by unfold slopeCount; positivity
  let j := bin (slopeCount b) hN m
  exact hs j ((of_decide_eq_true hc) j) m (bin_contains _ hN hm)

/-- Convert a dyadic box to the coordinates of the published integer ray
algorithm. The integer board has six blocks of side `2^15`. -/
def integerWidth (b : Box) : ℕ := 2^(15-b.level)

def integerBox (b : Box) : Wavefront.IntegerRay.Box :=
  ⟨b.ix * integerWidth b, b.iy * integerWidth b, integerWidth b⟩

theorem resolution_mul_width (b : Box) (hl : b.level ≤ 15) :
    resolution b * integerWidth b = Wavefront.IntegerRay.M := by
  simp only [resolution, integerWidth, Nat.mul_assoc, ← Nat.pow_add]
  rw [show b.level + (15-b.level) = 15 by omega]
  decide

theorem integer_box_onBoard {b : Box} (hb : onBoard b) (hl : b.level ≤ 15) :
    (integerBox b).x + (integerBox b).width ≤ Wavefront.IntegerRay.M ∧
    (integerBox b).y + (integerBox b).width ≤ Wavefront.IntegerRay.M := by
  have aux (i : ℕ) (hi : i < resolution b) :
      i * integerWidth b + integerWidth b ≤ Wavefront.IntegerRay.M := by
    rw [← resolution_mul_width b hl, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  exact ⟨aux _ hb.1,aux _ hb.2⟩

theorem integer_box_contains {b : Box} (hl : b.level ≤ 15) {x y : ℝ}
    (h : contains b x y) :
    ((integerBox b).x : ℝ) ≤ Wavefront.IntegerRay.M*x ∧
    (Wavefront.IntegerRay.M:ℝ)*x ≤ (integerBox b).x + ((integerBox b).width:ℝ) ∧
    ((integerBox b).y : ℝ) ≤ Wavefront.IntegerRay.M*y ∧
    (Wavefront.IntegerRay.M:ℝ)*y ≤ (integerBox b).y + ((integerBox b).width:ℝ) := by
  have hr : (resolution b : ℝ) * integerWidth b = Wavefront.IntegerRay.M := by
    exact_mod_cast resolution_mul_width b hl
  have hw : (0:ℝ) ≤ integerWidth b := by positivity
  have aux (i : ℕ) (u : ℝ) (hu : cellContains (resolution b) i u) :
      (i:ℝ)*integerWidth b ≤ (Wavefront.IntegerRay.M:ℝ)*u ∧
      (Wavefront.IntegerRay.M:ℝ)*u ≤ (i:ℝ)*integerWidth b + integerWidth b := by
    rw [← hr]
    have h1 := mul_le_mul_of_nonneg_right hu.1 hw
    have h2 := mul_le_mul_of_nonneg_right hu.2 hw
    constructor <;> linarith
  obtain ⟨hx,hx'⟩ := aux b.ix x h.1
  obtain ⟨hy,hy'⟩ := aux b.iy y h.2
  simpa only [integerBox, Nat.cast_mul] using And.intro hx ⟨hx',hy,hy'⟩

def scoreLeaf (peak : ℕ) (b : Box) : Bool :=
  decide (b.level ≤ 11 ∧ Wavefront.IntegerRay.score (integerBox b) (slopeCount b) ≤ peak*slopeCount b)

/-- Evaluating this Boolean executes the integer score on the visited boxes. -/
def verifyScore (peak : ℕ) : Bool := checkRoots (scoreLeaf peak) 11

theorem score_upper_triangle {P : ℝ → ℝ → Prop} (peak : ℕ)
    (hcheck : verifyScore peak = true)
    (hleaf : ∀ b : Box, onBoard b → b.ix ≤ b.iy → b.level ≤ 11 →
      Wavefront.IntegerRay.score (integerBox b) (slopeCount b) ≤ peak*slopeCount b →
      ∀ x y, x ≤ y → contains b x y → P x y) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) : P x y := by
  apply upper_triangle_sound (leaf := scoreLeaf peak) (fuel := 11) _ hcheck hx hy hxy
  intro b hboard ho hb
  obtain ⟨hl,hs⟩ := of_decide_eq_true hb
  exact hleaf b hboard ho hl hs

end Wavefront.BoxCover
