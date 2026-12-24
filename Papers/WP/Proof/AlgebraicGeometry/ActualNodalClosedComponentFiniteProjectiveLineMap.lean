import Papers.WP.Proof.AlgebraicGeometry.ActualNodalClosedComponentFiniteH1
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentDimension
import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCurveFiniteProjectiveLineMap

/-! Each original reduced closed component of a geometric nodal curve
admits a finite map to the original projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsReduced X] {g : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q g)

include F in
/-- The literal reduced subscheme of any original irreducible component,
in arbitrary genus, admits a finite map over the original algebraically
closed field to the original projective line. -/
theorem exists_actualNodal_closedComponent_finiteProjectiveLineMap (I : X.IdealSheafData)
    [IsReduced I.subscheme] (hI : Set.range I.subschemeι ∈ irreducibleComponents X) :
    ∃ f : I.subscheme ⟶ projectiveLine K,
      f ≫ lineStructureMorphism K = I.subschemeι ≫ q ∧ IsFinite f := by
  let : IsProper q := F.proper
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsNoetherian X := ⟨⟩
  let : IsIntegral I.subscheme := actualReducedClosedComponent_isIntegral I.subschemeι hI
  let : Module.Finite K (nativeStructureCohomology (I.subschemeι ≫ q) 1) :=
    actualNodal_closedComponent_nativeH1_finite q F I hI
  have hDim := actualNodal_closedComponent_dimension_eq_one q F.nodal I.subschemeι hI
  obtain ⟨U,hU,j,t,hj,_,ht⟩ :=
    actualNodal_closedComponent_exists_principalRationalPoint q F.nodal I.subschemeι hI
  exact exists_actualIntegralCurve_finiteProjectiveLineMap_of_cartierPoint
    (I.subschemeι ≫ q) hDim U hU j hj t ht

end WP.AlgebraicGeometry.MarkedCurves
