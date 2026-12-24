import Papers.WP.Proof.Geometry.ActualGlobalKleinPolygon
import Mathlib.Analysis.Convex.Join

noncomputable section
open Set
open WP.Geometry.CircularSectors

namespace WP.Geometry.CenterFans

/-- An actual closed Euclidean triangle with the original interior center. -/
def centerTriangle (c a b : ℂ) : Set ℂ := convexHull ℝ {c, a, b}

theorem mem_centerTriangle_iff (c a b x : ℂ) :
    x ∈ centerTriangle c a b ↔ ∃ y ∈ segment ℝ a b, x ∈ segment ℝ c y := by
  rw [centerTriangle, ← convexJoin_singleton_segment, mem_convexJoin]
  simp only [mem_singleton_iff, exists_eq_left]

theorem centerTriangle_direction_cone (c a b x : ℂ) (hx : x ∈ centerTriangle c a b) :
    x - c ∈ positiveCone (a - c) (b - c) := by
  obtain ⟨y, ⟨s, t, hs, ht, hst, hy⟩, u, v, hu, hv, huv, hx⟩ :=
    (mem_centerTriangle_iff c a b x).mp hx
  refine ⟨v * s, v * t, mul_nonneg hv hs, mul_nonneg hv ht, ?_⟩
  rw [← hx, ← hy, smul_add, smul_smul, smul_smul, smul_sub, smul_sub]
  have hcoef : v * s + v * t = v := by rw [← mul_add, hst, mul_one]
  have hcenter : u • c + v • c = c := by rw [← add_smul, huv, one_smul]
  have hcother : (v * s) • c + (v * t) • c = v • c := by rw [← add_smul, hcoef]
  linear_combination hcenter + hcother

/-- The whole actual affine radial line, with no restriction to finite endpoints. -/
def radialLine (c a : ℂ) : Set ℂ :=
  {x | (a - c).re * (x - c).im - (a - c).im * (x - c).re = 0}

theorem radialLine_mem_of_arg_eq (c a x : ℂ) (ha : a - c ≠ 0)
    (harg : (x - c).arg = (a - c).arg) : x ∈ radialLine c a := by
  have hray := Complex.sameRay_of_arg_eq harg.symm
  obtain ⟨r, _, hr⟩ := hray.exists_nonneg_left ha
  change (a - c).re * (x - c).im - (a - c).im * (x - c).re = 0
  rw [← hr]
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

def cyclicKeyInterval {n : ℕ} (k : Fin n → ℝ) (i : Fin n) (t : ℝ) : Prop :=
  if k i ≤ k (finRotate n i) then k i ≤ t ∧ t ≤ k (finRotate n i)
  else k i ≤ t ∨ t ≤ k (finRotate n i)

/-- Different consecutive closed circular intervals overlap only at endpoint keys.
The last/first interval retains both tails across the principal-argument cut. -/
theorem cyclic_interval_overlap_of_lt {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℝ)
    (hk : StrictMono k) (i j : Fin n) (hij : i < j) (t : ℝ)
    (hi : cyclicKeyInterval k i t) (hj : cyclicKeyInterval k j t) :
    t = k i ∨ t = k (finRotate n i) := by
  let : NeZero n := ⟨by omega⟩
  let i' := finRotate n i
  let j' := finRotate n j
  have hvi : i'.val = i.val + 1 := by
    dsimp only [i']
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
      Nat.mod_eq_of_lt (by have := j.isLt; change i.val < j.val at hij; omega)]
  have hii : i < i' := by change i.val < i'.val; omega
  have hi'j : i' ≤ j := by change i'.val ≤ j.val; change i.val < j.val at hij; omega
  change (if k i ≤ k i' then _ else _) at hi
  rw [ite_eq_left (hk hii).le] at hi
  change (if k j ≤ k j' then _ else _) at hj
  by_cases hlast : j.val + 1 = n
  · have hvj : j'.val = 0 := by
      dsimp only [j']
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
        hlast, Nat.mod_self]
    have hj'j : j' < j := by change j'.val < j.val; change i.val < j.val at hij; omega
    have hj'i : j' ≤ i := by change j'.val ≤ i.val; omega
    rw [ite_eq_right (not_le.mpr (hk hj'j))] at hj
    rcases hj with hj | hj
    · right
      exact le_antisymm hi.2 ((hk.monotone hi'j).trans hj)
    · left
      exact le_antisymm (hj.trans (hk.monotone hj'i)) hi.1
  · have hvj : j'.val = j.val + 1 := by
      dsimp only [j']
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < n),
        Nat.mod_eq_of_lt (by have := j.isLt; omega)]
    have hjj : j < j' := by change j.val < j'.val; omega
    rw [ite_eq_left (hk hjj).le] at hj
    right
    exact le_antisymm hi.2 ((hk.monotone hi'j).trans hj.1)

theorem cyclic_interval_overlap {n : ℕ} (hn : 2 ≤ n) (k : Fin n → ℝ)
    (hk : StrictMono k) (i j : Fin n) (hij : i ≠ j) (t : ℝ)
    (hi : cyclicKeyInterval k i t) (hj : cyclicKeyInterval k j t) :
    t = k i ∨ t = k (finRotate n i) ∨ t = k j ∨ t = k (finRotate n j) := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rcases cyclic_interval_overlap_of_lt hn k hk i j hlt t hi hj with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · rcases cyclic_interval_overlap_of_lt hn k hk j i hlt t hj hi with h | h
    exacts [Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inr (Or.inr h))]

end WP.Geometry.CenterFans
