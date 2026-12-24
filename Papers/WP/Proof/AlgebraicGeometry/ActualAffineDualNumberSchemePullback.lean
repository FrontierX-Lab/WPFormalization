import Papers.WP.Proof.AlgebraicGeometry.ActualAffineDualNumberScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The affine Cartier chart over the dual-number base is the spectrum of
its actual dual-number coordinate ring, with the original projections and marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TrivSqZeroExt
open scoped TensorProduct DualNumber

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K A : Type) [CommRing K] [CommRing A] [Algebra K A]

private abbrev q := Spec.algebraMap K A
private abbrev d := Spec.algebraMap K K[ε]
private abbrev T := A ⊗[K] K[ε]
private abbrev E := actualTensorDualNumberAlgEquiv K A
private abbrev c := pullbackSpecIso K A K[ε]
private abbrev β := Scheme.Spec.mapIso (E K A).toRingEquiv.toCommRingCatIso.symm.op

/-- The actual affine base-change scheme, read in the original dual-number ring. -/
def actualAffineDualNumberSchemePullbackIso :
    pullback (q K A) (d K) ≅ Spec (CommRingCat.of A[ε]) :=
  c K A ≪≫ β K A

/-- The projection to the original affine chart reads the original scalar
inclusion into its dual-number ring. -/
theorem actualAffineDualNumberSchemePullbackIso_inv_fst :
    (actualAffineDualNumberSchemePullbackIso K A).inv ≫ pullback.fst (q K A) (d K) =
      Spec.algebraMap A A[ε] := by
  have hc : (c K A).inv ≫ pullback.fst (q K A) (d K) = Spec.algebraMap A (T K A) := by
    rw [← pullbackSpecIso_hom_fst' K A K[ε], Iso.inv_hom_id_assoc]
  change ((β K A).inv ≫ (c K A).inv) ≫ pullback.fst (q K A) (d K) = _
  rw [Category.assoc, hc]
  change Spec.map (CommRingCat.ofHom (E K A).toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (T K A))) =
      Spec.map (CommRingCat.ofHom (algebraMap A A[ε]))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (E K A).commutes

private theorem affineTensorDualNumber_right :
    ((E K A).toAlgHom.restrictScalars K).comp
        (Algebra.TensorProduct.includeRight : K[ε] →ₐ[K] T K A) =
      actualDualNumberCoefficientMap (Algebra.ofId K A) := by
  apply DualNumber.algHom_ext
  change E K A ((1 : A) ⊗ₜ[K] (ε : K[ε])) =
    actualDualNumberCoefficientMap (Algebra.ofId K A) ε
  rw [actualTensorDualNumberAlgEquiv_eps, actualDualNumberCoefficientMap, DualNumber.lift_apply_eps]

/-- The projection to the infinitesimal base reads the actual inclusion of
its scalars and its square-zero variable. -/
theorem actualAffineDualNumberSchemePullbackIso_inv_snd :
    (actualAffineDualNumberSchemePullbackIso K A).inv ≫ pullback.snd (q K A) (d K) =
      Spec.map (CommRingCat.ofHom
        (actualDualNumberCoefficientMap (Algebra.ofId K A)).toRingHom) := by
  let ρ : K[ε] →ₐ[K] T K A := Algebra.TensorProduct.includeRight
  have hc : (c K A).inv ≫ pullback.snd (q K A) (d K) =
      Spec.map (CommRingCat.ofHom ρ.toRingHom) := pullbackSpecIso_inv_snd K A K[ε]
  change ((β K A).inv ≫ (c K A).inv) ≫ pullback.snd (q K A) (d K) = _
  rw [Category.assoc, hc]
  change Spec.map (CommRingCat.ofHom (E K A).toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom ρ.toRingHom) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (affineTensorDualNumber_right K A)

variable {K A}

/-- After the actual affine comparison, extension of an original marked
section still projects to that original section after its base map. -/
theorem actualAffineDualNumberSchemePullbackIso_mark_fst (p : A →ₐ[K] K) :
    Spec.map (CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom) ≫
        (actualAffineDualNumberSchemePullbackIso K A).inv ≫ pullback.fst (q K A) (d K) =
      d K ≫ Spec.map (CommRingCat.ofHom p.toRingHom) := by
  rw [actualAffineDualNumberSchemePullbackIso_inv_fst K A]
  change Spec.map (CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A A[ε])) =
      Spec.map (CommRingCat.ofHom (algebraMap K K[ε])) ≫ Spec.map (CommRingCat.ofHom p.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change actualDualNumberCoefficientMap p (inl a) = inl (p a)
  simp only [actualDualNumberCoefficientMap, DualNumber.lift_apply_inl]
  rfl

/-- The actual extended mark remains a section of the literal infinitesimal
base projection. -/
theorem actualAffineDualNumberSchemePullbackIso_mark_snd (p : A →ₐ[K] K) :
    Spec.map (CommRingCat.ofHom (actualDualNumberCoefficientMap p).toRingHom) ≫
        (actualAffineDualNumberSchemePullbackIso K A).inv ≫ pullback.snd (q K A) (d K) =
      𝟙 _ := by
  rw [actualAffineDualNumberSchemePullbackIso_inv_snd K A, ← Spec.map_comp, ← Spec.map_id]
  have h : (actualDualNumberCoefficientMap p).comp
      (actualDualNumberCoefficientMap (Algebra.ofId K A)) = AlgHom.id K K[ε] := by
    apply DualNumber.algHom_ext
    simp only [AlgHom.comp_apply, actualDualNumberCoefficientMap, DualNumber.lift_apply_eps,
      AlgHom.id_apply]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom h


section OriginalOpen

variable {S : Scheme.{0}} (f : S ⟶ Spec (CommRingCat.of K)) (U : S.affineOpens)

private abbrev chartRing := Γ(S, U.val)
private abbrev chart := U.property.fromSpec
private abbrev projection := pullback.fst f (d K)

private theorem chartScalar :
    let : Algebra K (chartRing U) := actualAffineMapAlgebra (chart U ≫ f)
    chart U ≫ f = Spec.algebraMap K (chartRing U) :=
  (Spec.map_preimage (chart U ≫ f)).symm

private theorem changedChartSquare :
    let : Algebra K (chartRing U) := actualAffineMapAlgebra (chart U ≫ f)
    IsPullback (pullback.snd (projection f) (chart U))
      (pullback.fst (projection f) (chart U) ≫ pullback.snd f (d K))
      (Spec.algebraMap K (chartRing U)) (d K) := by
  let : Algebra K (chartRing U) := actualAffineMapAlgebra (chart U ≫ f)
  have H := (IsPullback.of_hasPullback (projection f) (chart U)).flip.paste_vert
    (IsPullback.of_hasPullback f (d K))
  rw [chartScalar f U] at H
  exact H

/-- The actual pullback of an original affine open of the curve is the
spectrum of the dual numbers of its original section ring. -/
def actualOriginalAffineOpenDualNumberPullbackIso :
    pullback (projection f) (chart U) ≅ Spec (CommRingCat.of (chartRing U)[ε]) := by
  let : Algebra K (chartRing U) := actualAffineMapAlgebra (chart U ≫ f)
  exact (changedChartSquare f U).isoPullback ≪≫
    actualAffineDualNumberSchemePullbackIso K (chartRing U)

/-- The open chart comparison commutes with the projection to the original
affine scheme. -/
theorem actualOriginalAffineOpenDualNumberPullbackIso_inv_fst :
    (actualOriginalAffineOpenDualNumberPullbackIso f U).inv ≫
        pullback.snd (projection f) (chart U) =
      Spec.algebraMap (chartRing U) (chartRing U)[ε] := by
  let : Algebra K (chartRing U) := actualAffineMapAlgebra (chart U ≫ f)
  let H := changedChartSquare f U
  let I := actualAffineDualNumberSchemePullbackIso K (chartRing U)
  change (I.inv ≫ H.isoPullback.inv) ≫ pullback.snd (projection f) (chart U) = _
  rw [Category.assoc, H.isoPullback_inv_fst, actualAffineDualNumberSchemePullbackIso_inv_fst]

/-- The open chart comparison commutes with the original change of base. -/
theorem actualOriginalAffineOpenDualNumberPullbackIso_inv_snd :
    let : Algebra K (chartRing U) := actualAffineMapAlgebra (chart U ≫ f)
    (actualOriginalAffineOpenDualNumberPullbackIso f U).inv ≫
        pullback.fst (projection f) (chart U) ≫ pullback.snd f (d K) =
      Spec.map (CommRingCat.ofHom
        (actualDualNumberCoefficientMap (Algebra.ofId K (chartRing U))).toRingHom) := by
  let : Algebra K (chartRing U) := actualAffineMapAlgebra (chart U ≫ f)
  let H := changedChartSquare f U
  let I := actualAffineDualNumberSchemePullbackIso K (chartRing U)
  change (I.inv ≫ H.isoPullback.inv) ≫
    (pullback.fst (projection f) (chart U) ≫ pullback.snd f (d K)) = _
  rw [Category.assoc, H.isoPullback_inv_snd, actualAffineDualNumberSchemePullbackIso_inv_snd]

end OriginalOpen

end WP.AlgebraicGeometry.MarkedCurves
