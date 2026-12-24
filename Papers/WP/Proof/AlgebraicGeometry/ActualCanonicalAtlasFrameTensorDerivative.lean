import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasFrameTensorOpenSections
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasOpenDifferential

/-! The real tensor frame reads intrinsic derivatives on actual affine subopens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [X.IsSeparated]
  {p : X ⟶ Spec (CommRingCat.of K)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame p x) (x : X)
  {T : Type} [CommRing T] [Algebra K T] [Algebra (F x).ring T]
  (a : (F x).ring ⟶ CommRingCat.of T) (ha : a.hom = algebraMap (F x).ring T)

private abbrev O := (F x).originalOpen
private abbrev M := actualCanonicalModuleAtlasLine F
private abbrev u := (F x).toOriginal
private abbrev v := Spec.map a ≫ u F x
private abbrev A := (F x).ring

set_option maxRecDepth 2600 in
set_option maxHeartbeats 3000000 in
-- Factor the actual subopen through the original affine coordinate map and compare both towers.
/-- The actual frame tensor adjunct sends a derivative section from
an affine original subopen to the fundamental differential of its
pulled-back coordinate. -/
theorem actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_affineDerivative
    [Algebra.Etale (F x).ring T] [IsOpenImmersion (v F x a)]
    (hGround : let := (F x).ground; IsScalarTower K (F x).ring T)
    {V : X.Opens} (hAff : IsAffineOpen V) (hV : V ≤ O F x) (e : (v F x a) ⁻¹ᵁ V = ⊤)
    (b : Γ(X, V)) :
    let := (F x).ground
    let := hGround
    let L := (F x).line
    let P := ModuleCat.of T (T ⊗[A F x] L.coefficientModule)
    let N := tilde (R := CommRingCat.of T) P
    let d := (Scheme.Modules.pullbackPushforwardAdjunction (v F x a)).homEquiv (M F) N
      (actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha).hom
    let t := actualCanonicalModuleAtlasLine_affineDerivative F hAff hV b
    affinePushforwardAdjointTop (v F x a) d e t =
      (tilde.isoTop (R := CommRingCat.of T) P).hom
        (L.extensionFundamental (T := T) (D K T (affineTargetSectionMap (v F x a) e b))) := by
  let := (F x).ground
  let := hGround
  let L := (F x).line
  let B := A F x
  let S := Γ(X, V)
  let P := ModuleCat.of T (T ⊗[B] L.coefficientModule)
  let N := tilde (R := CommRingCat.of T) P
  let w := v F x a
  let β := affineTargetSectionMap w e
  let d := (Scheme.Modules.pullbackPushforwardAdjunction w).homEquiv (M F) N
    (actualCanonicalModuleAtlasLine_affineFrameTensorIso F x a ha).hom
  let t := actualCanonicalModuleAtlasLine_affineDerivative F hAff hV b
  let j := (F x).fromAffineOpen hAff hV
  let : Algebra K S := actualAffineMapAlgebra (hAff.fromSpec ≫ p)
  let : Algebra B S := actualAffineMapAlgebra j
  let : IsScalarTower K B S := (F x).overlapGroundTower hAff hV
  let : Algebra.Etale B S := (F x).overlapEtale hAff hV
  let : Algebra S T := actualAffineMapAlgebra (Spec.map β)
  have hβ : algebraMap S T = β.hom := by
    change (Spec.preimage (Spec.map β)).hom = β.hom
    rw [Spec.preimage_map]
  have hj : Spec.map β ≫ j = Spec.map a := by
    apply (cancel_mono (u F x)).1
    rw [Category.assoc, (F x).fromAffineOpen_comp hAff hV]
    exact specMap_affineTargetSectionMap w e hAff
  have hMap : Spec.preimage j ≫ β = a := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, hj]
  let : IsScalarTower B S T := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    rw [hβ, ← ha]
    exact (ConcreteCategory.congr_hom hMap z).symm
  let : IsScalarTower K S T := by
    apply IsScalarTower.of_algebraMap_eq
    intro z
    rw [IsScalarTower.algebraMap_apply K B S, ← IsScalarTower.algebraMap_apply B S T,
      ← IsScalarTower.algebraMap_apply K B T]
  let : IsOpenImmersion (Spec.map β) := by
    have hw : IsOpenImmersion (Spec.map β ≫ hAff.fromSpec) :=
      (specMap_affineTargetSectionMap w e hAff).symm ▸ inferInstanceAs (IsOpenImmersion w)
    exact IsOpenImmersion.of_comp (Spec.map β) hAff.fromSpec
  let : Algebra.Etale S T := actualAffineMapAlgebra_etale (Spec.map β)
  change affinePushforwardAdjointTop w d e t =
    (tilde.isoTop (R := CommRingCat.of T) P).hom (L.extensionFundamental (T := T) (D K T (β b)))
  rw [actualCanonicalModuleAtlasLine_affineFrameTensorIso_adjoint_subopen F x a ha hV e t]
  rw [show β = affineTargetSectionMap w e from rfl, ← extensionFrame_apply]
  apply congrArg ((tilde.isoTop (R := CommRingCat.of T) P).hom)
  apply (extensionFrame (T := T) (F x).frame).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  dsimp only [t]
  rw [actualCanonicalModuleAtlasLine_affineDerivative_coefficient F hAff hV]
  change β ((extensionFrame (T := S) (F x).frame).symm
    (L.extensionFundamental (T := S) (D K S b))) =
    (extensionFrame (T := T) (F x).frame).symm (L.extensionFundamental (T := T) (D K T (β b)))
  have hc (z : S) : algebraMap S T z = β z := DFunLike.congr_fun hβ z
  simp only [← hc]
  exact (L.extensionFundamental_frameCoeff_algebraMap (T := T) (F x).frame b).symm

end WP.AlgebraicGeometry.MarkedCurves
