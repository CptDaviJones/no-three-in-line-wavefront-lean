import Conjectures.NoThreeInLine.DensityGain.GridDirectionalRisk
import Conjectures.NoThreeInLine.DensityGain.JointScanGeometry

/-! Every pair of earlier collinear sites is covered by one of the
finite primitive direction classes, or by the row or column of its root. -/
namespace Wavefront.GridDirectionCover
open JointScan JointScan.Paper GridDirectionalRisk Finset

abbrev Index := (_d : ℕ) × ℤ
abbrev Dir := Option Index

def indices (n : ℕ) : Finset Dir :=
  insert none (((Ioc 0 n).sigma directions).image some)

def orient (swap : Bool) (p : Point) : Point := if swap then p.swap else p

@[simp] theorem orient_twice (s : Bool) (p : Point) : orient s (orient s p) = p := by
  cases s <;> rfl

@[simp] theorem orient_board (s : Bool) (n : ℕ) (p : Point) :
    orient s p ∈ board n ↔ p ∈ board n := by cases s <;> simp [orient,board,and_comm]

@[simp] theorem orient_key (s : Bool) (n : ℕ) (p : Point) :
    radiusKey n (orient s p) = radiusKey n p := by cases s <;> simp [orient,radiusKey,add_comm]

noncomputable def flat (k : ℕ) (p : Point) : Dir → Finset Point
  | none => (board (6*k)).filter (fun z => z.2 = p.2)
  | some ⟨d,b⟩ => sites k p d b

noncomputable def family (k : ℕ) (p : Point) (j : Bool × Dir) : Finset Point :=
  (flat k (orient j.1 p) j.2).image (orient j.1)

private theorem mem_family {k : ℕ} {p z : Point} {s : Bool} {j : Dir}
    (h : orient s z ∈ flat k (orient s p) j) : z ∈ family k p (s,j) :=
  mem_image.mpr ⟨orient s z,h,orient_twice s z⟩

def Early (n : ℕ) (p z : Point) : Prop :=
  z ≠ p ∧ z ∈ board n ∧ radiusKey n p ≤ radiusKey n z

theorem early_orient {n : ℕ} {p z : Point} (s : Bool) (h : Early n p z) :
    Early n (orient s p) (orient s z) :=
  ⟨(fun he => h.1 (by simpa using congrArg (orient s) he)),(orient_board ..).2 h.2.1,by simpa using h.2.2⟩

private def inc (p z : Point) (u v : ℤ) := ∃ t : ℤ,
  (z.1:ℤ) = p.1 + u*t ∧ (z.2:ℤ) = p.2 + v*t

private theorem swap_inc {p z : Point} {u v : ℤ} (h : inc p z u v) : inc p.swap z.swap v u :=
  h.imp fun _ he => ⟨he.2,he.1⟩

private theorem horiz {k : ℕ} {p z w : Point} (hp : p ∈ board (6*k))
    (hz : Early (6*k) p z) (hw : Early (6*k) p w)
    {u v : ℤ} (hg : Int.gcd u v = 1) (hle : v.natAbs ≤ u.natAbs)
    (hz' : inc p z u v) (hw' : inc p w u v) :
    ∃ j ∈ indices (6*k), z ∈ flat k p j ∧ w ∈ flat k p j := by
  classical
  by_cases hv : v = 0
  · refine ⟨none,mem_insert_self ..,?_,?_⟩
    · obtain ⟨t,_,ht⟩ := hz'
      exact mem_filter.mpr ⟨hz.2.1,by simpa [hv] using ht⟩
    · obtain ⟨t,_,ht⟩ := hw'
      exact mem_filter.mpr ⟨hw.2.1,by simpa [hv] using ht⟩
  have hu : 0 < u.natAbs := lt_of_lt_of_le (Int.natAbs_pos.mpr hv) hle
  obtain ⟨t,hx,hy⟩ := hz'
  have ht : t ≠ 0 := by
    intro he
    apply hz.1
    apply Prod.ext <;> [simpa [he] using hx; simpa [he] using hy]
  have hz1 : z.1 < 6*k := (show z.1 < 6*k ∧ z.2 < 6*k by simpa [board] using hz.2.1).1
  have hp1 : p.1 < 6*k := (show p.1 < 6*k ∧ p.2 < 6*k by simpa [board] using hp).1
  have hlen : u.natAbs ≤ 6*k := by
    have he : u*t = (z.1:ℤ)-p.1 := by linarith
    have hh : u.natAbs*t.natAbs ≤ 6*k := by rw [←Int.natAbs_mul,he]; omega
    exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ht)).trans hh
  let b := if 0 ≤ u then v else -v
  have hbn : b.natAbs = v.natAbs := by dsimp [b]; split_ifs <;> simp
  have hc : b.natAbs.Coprime u.natAbs := by
    rw [hbn,Nat.coprime_comm]
    exact hg
  have hb₀ : b ≠ 0 := by dsimp [b]; split_ifs <;> simp [hv]
  have hdir : b ∈ directions u.natAbs := by
    simp only [directions,mem_erase,mem_filter,mem_Icc]
    exact ⟨hb₀,⟨by omega,by omega⟩,hc⟩
  let i : Index := ⟨u.natAbs,b⟩
  have member (a : Point) (ha : Early (6*k) p a) (hh : inc p a u v) : a ∈ flat k p (some i) := by
    obtain ⟨l,h1,h2⟩ := hh
    apply mem_filter.mpr
    refine ⟨mem_erase.mpr ⟨ha.1,ha.2.1⟩,ha.2.2,?_⟩
    by_cases h : 0 ≤ u
    · have he : (u.natAbs:ℤ) = u := by omega
      use l
      simpa [i,b,h,he] using And.intro h1 h2
    · have he : (u.natAbs:ℤ) = -u := by omega
      use -l
      simpa [i,b,h,he] using And.intro h1 h2
  exact ⟨some i,mem_insert_of_mem (mem_image_of_mem some (mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hu,hlen⟩,hdir⟩)),
    member z hz ⟨t,hx,hy⟩,member w hw hw'⟩

private def liftPoint (p : Point) : ℤ × ℤ := (p.1,p.2)

theorem covers {k : ℕ} {p z w : Point} (hp : p ∈ board (6*k))
    (hz : Early (6*k) p z) (hw : Early (6*k) p w) (hc : col p z w) :
    ∃ j ∈ (univ : Finset Bool) ×ˢ indices (6*k),
      z ∈ family k p j ∧ w ∈ family k p j := by
  have hne : liftPoint p ≠ liftPoint z := by
    intro he
    exact hz.1 (Prod.ext (by have := congrArg Prod.fst he; dsimp [liftPoint] at this; omega)
      (by have := congrArg Prod.snd he; dsimp [liftPoint] at this; omega))
  obtain ⟨⟨u,v⟩,c,_,hg,hc'⟩ := GridLines.parametrization (liftPoint p) (liftPoint z) hne
  have rep (q : Point) (h : col p z q) : inc p q u v := by
    have he := hc' (liftPoint q) h
    exact ⟨c (liftPoint q),(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  have hz' := rep z (by simp [col,mul_comm])
  have hw' := rep w hc
  rcases le_total v.natAbs u.natAbs with h | h
  · obtain ⟨i,hi,h1,h2⟩ := horiz hp hz hw hg h hz' hw'
    exact ⟨(false,i),mem_product.mpr ⟨mem_univ _,hi⟩,mem_family (s := false) h1,mem_family (s := false) h2⟩
  · have hg' : Int.gcd v u = 1 := (Int.gcd_comm ..).trans hg
    obtain ⟨i,hi,h1,h2⟩ := horiz ((orient_board true ..).2 hp) (early_orient true hz)
      (early_orient true hw) hg' h (swap_inc hz') (swap_inc hw')
    exact ⟨(true,i),mem_product.mpr ⟨mem_univ _,hi⟩,mem_family (s := true) h1,mem_family (s := true) h2⟩

end Wavefront.GridDirectionCover
