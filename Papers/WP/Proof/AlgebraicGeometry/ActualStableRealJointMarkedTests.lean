import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFreshTests
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPantsExpansion

/-! All remaining tests are now on local data from the marked surfaces and the atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


open WP.External MeasureTheory WP.V5.GenuineChildCut



open WP.Analysis.DifferentialPolynomials

def MarkedTests : Prop :=
  (∀ g n, ∀ h : WP.Stable g n, Drop.freshTests h) ∧
  Leading.MarkedDecomposition ∧
  ∀ (g n : ℕ) (L : Fin n → ℝ) (hs : WP.Stable g n),
    (∀ i, 0 ≤ L i) → 0 < WP.dimension g n → Physical.LogComparison hs L

theorem MarkedTests.comparison (h : MarkedTests) : GeometricTests :=
  ⟨fun r s hs => Drop.diskTests_of_fresh hs (h.1 r s hs),
    h.2.1.length.leading (Physical.positive_log h.2.2).all,h.2.2⟩

theorem MarkedTests.identification (h : MarkedTests) :
    topologicalPsiTheory.psi = geometricPsi ∧
    OnJointAtlas h.comparison.geometry.classes ∧
    cuspVolume h.comparison.geometry = measuredCusp :=
  ⟨h.comparison.numerical,h.comparison.realization.1,h.comparison.cusp⟩
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
