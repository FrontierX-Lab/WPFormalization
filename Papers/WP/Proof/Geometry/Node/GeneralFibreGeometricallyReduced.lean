import Papers.WP.Proof.Geometry.Node.ProjectiveNodalConicReduced
import Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-! Every actual field-point fibre of the unchanged family is reduced.
All field maps, including residue-field points and extensions, are covered. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.GeneralFibreReduced
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable (K L : Type u) [Field K] [Field L] (ρ : Polynomial K →+* L)

theorem fibre_reduced : IsReduced (GeneralFieldFibre.Fibre K L ρ) := by
  by_cases h : GeneralFieldFibre.scalarValue K L ρ = 0
  · let : IsReduced (ProjectiveNode.conic L) := ProjectiveNodalReduced.conic_reduced L
    exact isReduced_of_isOpenImmersion (GeneralFibreGlobal.zeroFibreIso K L ρ h).hom
  · exact GeneralFibreGlobal.nonzero_reduced K L ρ h

theorem geometricallyReduced : GeometricallyReduced (ProjectiveSmoothing.structureMorphism K) := by
  constructor
  refine (geometrically_iff_of_isClosedUnderIsomorphisms
    (P := IsReduced) (f := ProjectiveSmoothing.structureMorphism K)).mpr ?_
  intro E _ y
  let σ : Polynomial K →+* E := (Spec.preimage y).hom
  have h : GeneralFieldFibre.fieldPoint K E σ = y := Spec.map_preimage y
  let e : GeneralFieldFibre.Fibre K E σ ≅
      pullback (ProjectiveSmoothing.structureMorphism K) y := pullback.congrHom rfl h
  let : IsReduced (GeneralFieldFibre.Fibre K E σ) := fibre_reduced K E σ
  exact isReduced_of_isOpenImmersion e.inv

theorem residueFibre_reduced (x : Spec (CommRingCat.of (Polynomial K))) :
    IsReduced ((ProjectiveSmoothing.structureMorphism K).fiber x) := by
  let : GeometricallyReduced (ProjectiveSmoothing.structureMorphism K) := geometricallyReduced K
  infer_instance

theorem residueFibre_geometricallyReduced (x : Spec (CommRingCat.of (Polynomial K))) :
    GeometricallyReduced ((ProjectiveSmoothing.structureMorphism K).fiberToSpecResidueField x) := by
  let : GeometricallyReduced (ProjectiveSmoothing.structureMorphism K) := geometricallyReduced K
  infer_instance

theorem fieldExtension_reduced (x : Spec (CommRingCat.of (Polynomial K)))
    (E : Type u) [Field E]
    (y : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of ((Spec (CommRingCat.of (Polynomial K))).residueField x))) :
    IsReduced (pullback ((ProjectiveSmoothing.structureMorphism K).fiberToSpecResidueField x) y) := by
  exact pullback_of_geometrically
    (residueFibre_geometricallyReduced K x).geometrically_isReduced E y

theorem complex_geometricallyReduced : GeometricallyReduced
    (ProjectiveSmoothing.structureMorphism ℂ) := geometricallyReduced ℂ
end WP.Geometry.GeneralFibreReduced
