import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalGeometry

/-! Retain the original orbifold measure and the mixed classes on every admissible slice. -/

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

variable (h : PhysicalApproximation)
    (f : ∀ g n, WP.Stable g n → GermForgetful g n) (s : SortedDVV)

theorem physical_volume_eq (P : WP.PsiTheory) (L : Fin n → ℝ)
    (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    wpVolume (physicalGeometry h f s P) g n L =
      (actualWPStableMeasure g n hs L hL Set.univ).toReal := by
  change (actualWPModuliMeasure g n L Set.univ).toReal = _
  rw [← map_actualWPStableModuliEquiv g n L hs hL,Measure.map_apply
    (actualWPStableModuliEquiv g n L hs hL).measurable MeasurableSet.univ,Set.preimage_univ]

theorem physical_measure (P : WP.PsiTheory) (L : Fin n → ℝ)
    (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    ((physicalGeometry h f s P).wpMeasure g n L).map (actualWPStableModuliEquiv g n L hs hL) =
      actualWPStableMeasure g n hs L hL :=
  map_actualWPStableModuliEquiv g n L hs hL

theorem physical_classes_independent (P Q : WP.PsiTheory) :
    (physicalGeometry h f s P).classes = (physicalGeometry h f s Q).classes := rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
