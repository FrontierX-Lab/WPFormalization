import Papers.WP.Proof.AlgebraicGeometry.ActualBranchClosedNodeTest
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothUnmarkedClosedTest

/-! Integrality and smoothness of the actual stable generic curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra

variable {K : Type} [Field K] [IsAlgClosed K]

theorem smooth_source {g : ℕ} (F : StableMarkedCurveFamily (pt K) g 0)
    (a : pt K ⟶ pt ℂ) (hs : Smooth F.prestable.projection) :
    IsIntegral F.prestable.curve ∧ (∀ z, SmoothAt F.prestable.projection z) ∧
      topologicalKrullDim F.prestable.curve ≤ 1 := by
  have h : Smooth (𝟙 _ ≫ F.prestable.projection) := by rw [Category.id_comp]; exact hs
  have hd := RationalGluing.smooth_open_dimension F (𝟙 _)
  rw [Category.id_comp] at hd
  let _ := actualMarkedIrreducibleFibres_of_smooth a F K (𝟙 _)
  let b := pullback.fst F.prestable.projection (𝟙 _)
  let _ : IrreducibleSpace ↥F.prestable.curve :=
    Function.Surjective.irreducibleSpace b.continuous b.homeomorph.surjective
  let _ := atWorstNodal_isReduced _ (BoundedPole.field_fibre F).nodal
  exact ⟨isIntegral_of_irreducibleSpace_of_isReduced _,smoothAt_of_smooth _,
    (BoundedPole.field_fibre F).dimension.le⟩
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
