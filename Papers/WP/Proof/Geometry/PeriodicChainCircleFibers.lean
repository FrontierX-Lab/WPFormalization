import Papers.WP.Proof.Geometry.ActualPrimitiveIdealCycle
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section
open Set unitInterval

namespace WP.Geometry.PeriodicIntervalChains

/-- The genuine affine parametrization from the right end to the left end of a chain piece. -/
def chainPoint (r : ℕ → ℝ) (k : ℕ) (u : I) : ℝ :=
  (1-(u : ℝ))*r k+(u : ℝ)*r (k+1)

@[simp] theorem chainPoint_zero (r : ℕ → ℝ) (k : ℕ) : chainPoint r k 0 = r k := by
  simp [chainPoint]

@[simp] theorem chainPoint_one (r : ℕ → ℝ) (k : ℕ) : chainPoint r k 1 = r (k+1) := by
  simp [chainPoint]

theorem chainPoint_bounds (r : ℕ → ℝ) (hr : StrictAnti r) (k : ℕ) (u : I) :
    r (k+1) ≤ chainPoint r k u ∧ chainPoint r k u ≤ r k := by
  have hh := hr (Nat.lt_succ_self k)
  dsimp only [chainPoint]
  constructor <;> nlinarith [u.property.1, u.property.2]

theorem chainPoint_eq_start (r : ℕ → ℝ) (hr : StrictAnti r) (k : ℕ) (u : I) :
    chainPoint r k u = r k ↔ u = 0 := by
  constructor
  · intro he
    apply Subtype.ext
    have hh := hr (Nat.lt_succ_self k)
    dsimp only [chainPoint] at he
    change (u : ℝ) = 0
    nlinarith [u.property.1]
  · rintro rfl
    exact chainPoint_zero r k

theorem chainPoint_eq_end (r : ℕ → ℝ) (hr : StrictAnti r) (k : ℕ) (u : I) :
    chainPoint r k u = r (k+1) ↔ u = 1 := by
  constructor
  · intro he
    apply Subtype.ext
    have hh := hr (Nat.lt_succ_self k)
    dsimp only [chainPoint] at he
    change (u : ℝ) = 1
    nlinarith [u.property.2]
  · rintro rfl
    exact chainPoint_one r k

/-- This uses the actual subgroup of real integer multiples; signed periods are retained. -/
theorem circle_eq_iff_period (q s x y : ℝ) (hqs : q = s ∨ q = -s) :
    (x : AddCircle q) = (y : AddCircle q) ↔ ∃ z : ℤ, x-y = (z : ℝ)*s := by
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul]
  rcases hqs with rfl | rfl
  · exact ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩
  · constructor
    · rintro ⟨z, hz⟩
      exact ⟨-z, by push_cast; linarith⟩
    · rintro ⟨z, hz⟩
      exact ⟨-z, by push_cast; linarith⟩

/-- Within a single closed fundamental interval the only circle identifications are
identity and the two actual opposite endpoints. -/
theorem circle_eq_iff_in_period (q s a x y : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s)
    (hx : x ∈ Icc a (a + s)) (hy : y ∈ Icc a (a + s)) :
    (x : AddCircle q) = (y : AddCircle q) ↔
      x=y ∨ (x=a ∧ y=a+s) ∨ (x=a+s ∧ y=a) := by
  rw [circle_eq_iff_period q s x y hqs]
  constructor
  · rintro ⟨z, hz⟩
    have hzlo : (-1:ℝ) ≤ (z : ℝ) := by nlinarith [hx.1, hy.2]
    have hzhi : (z : ℝ) ≤ (1:ℝ) := by nlinarith [hx.2, hy.1]
    have hlo : (-1:ℤ) ≤ z := by exact_mod_cast hzlo
    have hhi : z ≤ (1:ℤ) := by exact_mod_cast hzhi
    have hc : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hc with rfl | rfl | rfl
    · right; left
      norm_num at hz
      constructor <;> linarith [hx.1, hy.2]
    · left
      norm_num at hz
      linarith
    · right; right
      norm_num at hz
      constructor <;> linarith [hx.2, hy.1]
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩

/-- Exact original cyclic successor, including the single-index and final-index wrap. -/
theorem finRotate_eq_iff (m : ℕ) (k l : Fin m) :
    finRotate m k = l ↔ k.val+1=l.val ∨ (k.val+1=m ∧ l.val=0) := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m =>
    have hkl := k.isLt
    have hll := l.isLt
    rw [← Fin.val_inj, coe_finRotate]
    split_ifs with h
    · subst k
      change (0=l.val) ↔ m+1=l.val ∨ (m+1=m+1 ∧ l.val=0)
      omega
    · have hk : k.val ≠ m := by
        intro he
        apply h
        exact Fin.ext he
      omega

/-- Precisely the adjacent-endpoint relation on the finite disjoint union of REAL arcs.
The equality case and both directed endpoint cases are explicit, also when m=1. -/
def cyclicEndpointRel (m : ℕ) (a b : Fin m × I) : Prop :=
  a=b ∨ (a.2=1 ∧ b.2=0 ∧ finRotate m a.1=b.1) ∨
    (a.2=0 ∧ b.2=1 ∧ finRotate m b.1=a.1)

/-- Two points of a strictly decreasing real chain are equal only within the same piece
or at an actual consecutive endpoint. -/
theorem chainPoint_eq_iff (r : ℕ → ℝ) (hr : StrictAnti r) (k l : ℕ) (u v : I) :
    chainPoint r k u = chainPoint r l v ↔
      (k=l ∧ u=v) ∨ (k+1=l ∧ u=1 ∧ v=0) ∨ (l+1=k ∧ u=0 ∧ v=1) := by
  constructor
  · intro he
    obtain ⟨hklo, hkhi⟩ := chainPoint_bounds r hr k u
    obtain ⟨hllo, hlhi⟩ := chainPoint_bounds r hr l v
    rcases lt_trichotomy k l with hkl | rfl | hlk
    · have hrl := hr.antitone (show k+1 ≤ l by omega)
      have hre : r (k+1) = r l := by linarith
      have hkl' := hr.injective hre
      right; left
      exact ⟨hkl', (chainPoint_eq_end r hr k u).mp (by linarith),
        (chainPoint_eq_start r hr l v).mp (by linarith)⟩
    · left
      refine ⟨rfl, Subtype.ext ?_⟩
      have hh := hr (Nat.lt_succ_self k)
      dsimp only [chainPoint] at he
      change (u : ℝ) = (v : ℝ)
      nlinarith
    · have hrl := hr.antitone (show l+1 ≤ k by omega)
      have hre : r (l+1) = r k := by linarith
      right; right
      exact ⟨hr.injective hre, (chainPoint_eq_start r hr k u).mp (by linarith),
        (chainPoint_eq_end r hr l v).mp (by linarith)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp

/-- The genuine chain map into the actual additive circle, with the original signed q. -/
def chainCircleMap (r : ℕ → ℝ) (m : ℕ) (q : ℝ) (a : Fin m × I) : AddCircle q :=
  (chainPoint r a.1.val a.2 : ℝ)


theorem chainPoint_full_bounds (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (k : Fin m) (u : I) : r m ≤ chainPoint r k.val u ∧ chainPoint r k.val u ≤ r 0 := by
  obtain ⟨hl, hh⟩ := chainPoint_bounds r hr k.val u
  exact ⟨(hr.antitone (show k.val+1 ≤ m by omega)).trans hl,
    hh.trans (hr.antitone (Nat.zero_le k.val))⟩

theorem chainPoint_eq_top (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (k : Fin m) (u : I) : chainPoint r k.val u = r 0 ↔ k.val=0 ∧ u=0 := by
  have hh := chainPoint_bounds r hr k.val u
  have he := hr.antitone (Nat.zero_le k.val)
  constructor
  · intro hx
    have hk : r k.val = r 0 := by linarith [hh.2]
    exact ⟨hr.injective hk, (chainPoint_eq_start r hr k.val u).mp (hx.trans hk.symm)⟩
  · rintro ⟨hk, rfl⟩
    simp [hk]

theorem chainPoint_eq_bottom (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (k : Fin m) (u : I) : chainPoint r k.val u = r m ↔ k.val+1=m ∧ u=1 := by
  have hh := chainPoint_bounds r hr k.val u
  have he := hr.antitone (show k.val+1 ≤ m by omega)
  constructor
  · intro hx
    have hk : r (k.val+1) = r m := by linarith [hh.1]
    exact ⟨hr.injective hk, (chainPoint_eq_end r hr k.val u).mp (hx.trans hk.symm)⟩
  · rintro ⟨hk, rfl⟩
    simp [hk]

/-- Complete exact fibers: there are no accidental identifications of nonendpoint
points, even for a one-piece cycle or a negative original real period q. -/
theorem chainCircleMap_eq_iff (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ)
    (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s) (hp : r m = r 0 - s)
    (a b : Fin m × I) :
    chainCircleMap r m q a = chainCircleMap r m q b ↔ cyclicEndpointRel m a b := by
  have hp' : r m+s=r 0 := by linarith
  have ha := chainPoint_full_bounds r hr m a.1 a.2
  have hb := chainPoint_full_bounds r hr m b.1 b.2
  have hc := circle_eq_iff_in_period q s (r m)
    (chainPoint r a.1.val a.2) (chainPoint r b.1.val b.2) hs hqs
    (by rw [hp']; exact ha) (by rw [hp']; exact hb)
  change _ ↔ a=b ∨ (a.2=1 ∧ b.2=0 ∧ finRotate m a.1=b.1) ∨
    (a.2=0 ∧ b.2=1 ∧ finRotate m b.1=a.1)
  rw [show chainCircleMap r m q a = chainCircleMap r m q b ↔ _ from hc]
  rw [hp']
  constructor
  · rintro (he | ⟨hlo, hhi⟩ | ⟨hhi, hlo⟩)
    · rcases (chainPoint_eq_iff r hr a.1.val b.1.val a.2 b.2).mp he with
        ⟨hk, hu⟩ | ⟨hk, hu, hv⟩ | ⟨hk, hu, hv⟩
      · exact Or.inl (Prod.ext (Fin.ext hk) hu)
      · exact Or.inr (Or.inl ⟨hu, hv, (finRotate_eq_iff m a.1 b.1).mpr (Or.inl hk)⟩)
      · exact Or.inr (Or.inr ⟨hu, hv, (finRotate_eq_iff m b.1 a.1).mpr (Or.inl hk)⟩)
    · obtain ⟨hk, hu⟩ := (chainPoint_eq_bottom r hr m a.1 a.2).mp hlo
      obtain ⟨hl, hv⟩ := (chainPoint_eq_top r hr m b.1 b.2).mp hhi
      exact Or.inr (Or.inl ⟨hu, hv, (finRotate_eq_iff m a.1 b.1).mpr (Or.inr ⟨hk, hl⟩)⟩)
    · obtain ⟨hk, hu⟩ := (chainPoint_eq_top r hr m a.1 a.2).mp hhi
      obtain ⟨hl, hv⟩ := (chainPoint_eq_bottom r hr m b.1 b.2).mp hlo
      exact Or.inr (Or.inr ⟨hu, hv, (finRotate_eq_iff m b.1 a.1).mpr (Or.inr ⟨hl, hk⟩)⟩)
  · rintro (rfl | ⟨hu, hv, hn⟩ | ⟨hu, hv, hn⟩)
    · exact Or.inl rfl
    · rcases (finRotate_eq_iff m a.1 b.1).mp hn with h | ⟨h, h0⟩
      · left
        simp [hu, hv, h]
      · right; left
        exact ⟨(chainPoint_eq_bottom r hr m a.1 a.2).mpr ⟨h, hu⟩,
          (chainPoint_eq_top r hr m b.1 b.2).mpr ⟨h0, hv⟩⟩
    · rcases (finRotate_eq_iff m b.1 a.1).mp hn with h | ⟨h, h0⟩
      · left
        simp [hu, hv, h]
      · right; right
        exact ⟨(chainPoint_eq_top r hr m a.1 a.2).mpr ⟨h0, hu⟩,
          (chainPoint_eq_bottom r hr m b.1 b.2).mpr ⟨h, hv⟩⟩

/-- The true chain map is continuous on the finite disjoint union with its product topology. -/
theorem continuous_chainCircleMap (r : ℕ → ℝ) (m : ℕ) (q : ℝ) :
    Continuous (chainCircleMap r m q) := by
  have hr (j : ℕ → ℝ) : Continuous (fun a : Fin m × I => j a.1.val) :=
    (continuous_of_discreteTopology (f := fun k : Fin m => j k.val)).comp continuous_fst
  apply (AddCircle.continuous_mk' q).comp
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul (hr r)).add
    ((continuous_subtype_val.comp continuous_snd).mul (hr (fun k => r (k+1))))

/-- Actual surjectivity follows from real period reduction, true chain coverage and
solving one affine segment parameter; no circle-cover premise is assumed. -/
theorem chainCircleMap_surjective (r : ℕ → ℝ) (hr : StrictAnti r) (m : ℕ) (hm : 0 < m)
    (q s : ℝ) (hs : 0 < s) (hqs : q = s ∨ q = -s) (hp : r m = r 0 - s) :
    Function.Surjective (chainCircleMap r m q) := by
  intro y
  refine Quotient.inductionOn y ?_
  intro x
  obtain ⟨n, hnlo, hnhi⟩ := WP.Geometry.HyperbolicDirichlet.exists_signed_period_reduce
    s hs.ne' (r m) x
  rw [abs_of_pos hs] at hnhi
  obtain ⟨k, hk, hlo, hhi⟩ := exists_chain_piece r m hm (x+(n : ℝ)*s)
    ⟨hnlo, by linarith⟩
  have hwidth : 0 < r k-r (k+1) := sub_pos.mpr (hr (Nat.lt_succ_self k))
  let u : I := ⟨(r k-(x+(n : ℝ)*s))/(r k-r (k+1)),
    div_nonneg (by linarith) hwidth.le, (div_le_one hwidth).mpr (by linarith)⟩
  refine ⟨(⟨k, hk⟩, u), ?_⟩
  apply (circle_eq_iff_period q s _ x hqs).mpr
  refine ⟨n, ?_⟩
  change (1-(r k-(x+(n : ℝ)*s))/(r k-r (k+1)))*r k+
    ((r k-(x+(n : ℝ)*s))/(r k-r (k+1)))*r (k+1)-x=(n : ℝ)*s
  field_simp [hwidth.ne']
  ring

end WP.Geometry.PeriodicIntervalChains
