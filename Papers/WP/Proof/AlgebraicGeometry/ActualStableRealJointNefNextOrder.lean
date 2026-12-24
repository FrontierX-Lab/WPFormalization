import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextTransferRow

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

open WP.External WP.Analysis.DifferentialPolynomials

/-- The only local comparisons needed by this sufficient criterion are ratios
of a rational convolution of the children to the same positive child row. -/
def AdjacentChildOrder (P : PsiTheory) (g : ℕ) : Prop :=
  let W := scaledChild P g []
  let N := orderNumerator (3 * g - 2) W
  ∀ i : ℕ, i + 6 ≤ 3 * g - 2 → N (i + 1) * W i ≤ N i * W (i + 1)

theorem mixedJ_of_order (P : PsiTheory) {g : ℕ} (hg : 4 ≤ g)
    (h : AdjacentChildOrder P g) {k : ℕ} (hk : 5 ≤ k) (ht : k < 3 * g - 2) :
    mixedJ P g (k - 1) * mixedJ P g (k + 1) ≤ mixedJ P g k ^ 2 := by
  apply scaled_minor P (by omega) k (3 * g - 2 - (k + 1)) (by omega) (by omega)
  exact fun i hi => h i (by omega)

theorem original_of_order
    (R : Nonempty (IntersectionRealization.{0} topologicalPsiTheory))
    (h : ∀ g : ℕ, 4 ≤ g → AdjacentChildOrder topologicalPsiTheory g) :
    ∀ P : PsiTheory, ∀ g : ℕ, 2 ≤ g → Nonempty (OnePointNefRealization.{0} P g) := by
  obtain ⟨_, _, he⟩ := remaining_after_four
  apply he.mpr
  exact ⟨R, fun g _ hg hk ht _ => mixedJ_of_order topologicalPsiTheory hg (h g hg) hk (by omega)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
