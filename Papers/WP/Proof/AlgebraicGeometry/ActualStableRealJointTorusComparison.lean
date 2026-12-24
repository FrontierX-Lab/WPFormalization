import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusVolume
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTorusPolynomial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGeometricIntersection

/-! Compare both torus calculations and reduce positive masses to a compact recursion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External MeasureTheory WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Leading


namespace Cutting

theorem torus_agree (L : Fin 1 → ℝ) (hL : ∀ i, 0 < L i) :
    (actualWPModuliMeasure 1 1 L Set.univ).toReal = boundaryValue 1 1 L :=
  (Fixed.Trinion.Single.volume L hL).trans (torus_polynomial L).symm

theorem torus_pairing : TorusPairing := by
  intro x hx
  let l := [x].get
  have h : ∀ i, 0 < l i := by
    intro i
    exact (show ∀ t ∈ [x], 0 < t by simp [hx]) _ (List.get_mem [x] i)
  unfold observed volumeAt paired
  rw [ite_eq_left (show 2 < 2 * 1 + [x].length by simp)]
  exact torus_agree l h

theorem positive_iff_recursion : MassIdentity ↔ Law paired := by
  rw [positive_iff_cut,and_iff_right torus_pairing]

theorem full_iff_recursion :
    (∀ (g n : ℕ) (L : Fin n → ℝ), WP.Stable g n → (∀ i, 0 ≤ L i) →
      (actualWPModuliMeasure g n L Set.univ).toReal = boundaryValue g n L) ↔
      Law paired ∧ CuspLimit ∧ ClosedPairing := by
  rw [comparison_iff,positive_iff_recursion]

theorem descendants_of_cut (h : Law paired) (P : WP.PsiTheory) :
    geometricPsi = P.psi :=
  (positive_iff_recursion.mpr h).signed_eq P

end Cutting

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
