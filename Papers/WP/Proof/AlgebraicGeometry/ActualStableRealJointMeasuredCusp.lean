import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointComparisonInputs

/-! Align the measured cusp volume and the canonical numerical theory. -/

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

def measuredCusp (g n : ℕ) :=
  (actualWPModuliMeasure g n (fun _ => 0) Set.univ).toReal

namespace ComparisonInputs

variable (C : ComparisonInputs)


theorem canonical : C.theory = topologicalPsiTheory :=
  WP.PsiTheory.eq_of_unique _ _

theorem measured_cusp (g n : ℕ) :
    cuspVolume C.geometry g n = measuredCusp g n := rfl

theorem measured_family :
    cuspVolume C.geometry = measuredCusp := by
  funext r s
  exact C.measured_cusp r s

end ComparisonInputs

theorem stable_cusp (h : WP.Stable g n) :
    measuredCusp g n =
      (actualWPStableMeasure g n h (fun _ => 0) (fun _ => le_rfl) Set.univ).toReal := by
  unfold measuredCusp
  rw [← map_actualWPStableModuliEquiv g n (fun _ => 0) h (fun _ => le_rfl),
    Measure.map_apply (actualWPStableModuliEquiv g n (fun _ => 0) h
      (fun _ => le_rfl)).measurable MeasurableSet.univ,Set.preimage_univ]


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
