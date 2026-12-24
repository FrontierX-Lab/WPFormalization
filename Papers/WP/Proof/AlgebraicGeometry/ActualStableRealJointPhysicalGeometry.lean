import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalSlices

/-! The physical fixed-boundary measures, the germ projection and the same intersection classes. -/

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

def physicalClasses := jointClasses (representatives_of_measures actualWPModuliMeasure h.total)

theorem physical_atlas : OnJointAtlas (physicalClasses h) :=
  jointClasses_atlas (representatives_of_measures actualWPModuliMeasure h.total)

include h in
theorem physical_volume (L : Fin n → ℝ) (hs : WP.Stable g n) (hL : ∀ i, 0 ≤ L i) :
    (actualWPStableMeasure g n hs L hL Set.univ).toReal =
      ∑ d ∈ WP.degreeTuples g n, geometricBracket (physicalClasses h g n) d *
        ∏ i, L i ^ (2 * d i) / ((4 : ℝ) ^ d i * (2 * d i + 1).factorial) :=
  (volume_on_joint_atlas hs _ (physical_atlas h) _ L (h g n L hs hL)).2

def physicalTheory : WP.PsiTheory :=
  germTheory _ (physical_atlas h) f s

def physicalIntersection (P : WP.PsiTheory) : IntersectionRealization.{0} P :=
  germIntersection _ (physical_atlas h) f s P

def physicalGeometry (P : WP.PsiTheory) : WeilPeterssonGeometry.{0,0} P :=
  actualWeilPeterssonGeometryOfVolumeComparison (physicalIntersection h f s P)
    (fun g n L hs hL => (volume_on_joint_atlas hs _ (physical_atlas h)
      (actualWPModuliMeasure g n L) L (h.total g n L hs hL)).2)

theorem physical_psi : (physicalTheory h f s).psi = geometricPsi := rfl

theorem physical_classes (P : WP.PsiTheory) : (physicalGeometry h f s P).classes =
    physicalClasses h := rfl

theorem physical_intersection (P : WP.PsiTheory) :
    (physicalGeometry h f s P).toIntersectionRealization = physicalIntersection h f s P := rfl

theorem physical_mixed (P : WP.PsiTheory) (m : ℕ) (d : Fin n → ℕ) :
    mixedIntegral ((physicalGeometry h f s P).classes g n) m d = actualMixed hr m d :=
  mixed_identity hr _ (physical_atlas h) m d

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
