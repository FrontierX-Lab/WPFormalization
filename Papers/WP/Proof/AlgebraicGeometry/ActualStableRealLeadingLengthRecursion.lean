import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRawInterior

/-! From the physical fixed-boundary length recursion to the actual descendant equation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

def rawPieces (g : ℕ) (x : ℝ) (L : List ℝ) :=
  (∑ j ∈ Finset.range L.length, rawCuff g j x L) + 1 / 2 * rawLoop g x L +
    1 / 2 * ∑ k ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range L.length).powerset,
      rawParts g k (fun i => decide (i ∈ I)) x L

/-- The unfolding at a distinguished geodesic boundary. The length mass is the product
of the labelled lengths times the measure of the whole fixed-boundary space. -/
def LengthRecursion : Prop :=
  ∀ (g : ℕ), 2 ≤ g → ∀ (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    0 < x → (∀ y ∈ L, 0 < y) → mass g (x :: L) = rawPieces g x L

theorem rawPieces_dilate (h : PhysicalApproximation) (g : ℕ) (hg : 2 ≤ g)
    (x r : ℝ) (hr : 2 ≤ r) (L : List ℝ) (hp : ∀ t ∈ L, 0 ≤ t) :
    rawPieces g (r * x) (dilate r L) = r ^ degree g (L.length + 1) * pieces g r x L := by
  have hl : (dilate r L).length = L.length := List.length_map _
  rw [rawPieces, hl, rawLoop_dilate _ hg _ _ hr, pieces, mul_add, mul_add]
  congr 1
  · congr 1
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj =>
        rawCuff_dilate h g hg j x r hr L hp (Finset.mem_range.mp hj)
    · ring
  · rw [mul_left_comm (r ^ _) (1 / 2 : ℝ), Finset.mul_sum _ _ (r ^ _)]
    refine congrArg _ (Finset.sum_congr rfl fun k hk => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ =>
      rawParts_dilate g k hg (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _ x r hr L

theorem LengthRecursion.rescaled (c : LengthRecursion) (h : PhysicalApproximation)
    (g : ℕ) (hg : 2 ≤ g) (x r : ℝ) (hr : 2 ≤ r) (L : List ℝ) (hl : L.length + 1 ≤ 3 * g - 3)
    (hx : 0 < x) (hp : ∀ t ∈ L, 0 < t) : sheet g r (x :: L) = pieces g r x L := by
  have hr' : 0 < r := by linarith
  have hL : ∀ t ∈ dilate r L, 0 < t := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact mul_pos hr' (hp s hs)
  have H := c g hg (r * x) (dilate r L) (by simpa [dilate] using hl) (mul_pos hr' hx) hL
  rw [rawPieces_dilate h g hg x r hr L (fun t ht => (hp t ht).le)] at H
  have E := (mass_dilate g (x :: L) r hr).symm.trans H
  exact mul_left_cancel₀ (pow_ne_zero _ hr'.ne') E

theorem LengthRecursion.leading (c : LengthRecursion) (h : PhysicalApproximation) :
    PositivePants := by
  intro g hg x L hl hx hp
  have hp' : ∀ t ∈ L, 0 ≤ t := fun t ht => (hp t ht).le
  exact tendsto_nhds_unique
    ((sheet_limit h g (x :: L) (by simpa [hx.le] using hp')).congr'
      ((eventually_ge_atTop 2).mono fun r hr => c.rescaled h g hg x r hr L hl hx hp))
    (pieces_limit h g x L hx hp')

theorem LengthRecursion.sorted (c : LengthRecursion) (h : PhysicalApproximation) :
    SortedDVV :=
  (c.leading h).sorted

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
