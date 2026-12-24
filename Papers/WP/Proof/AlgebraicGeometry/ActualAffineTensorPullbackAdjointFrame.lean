import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTensorPullbackComposition

/-! The affine tensor frame reads the literally adjoint section of
the original associated module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A T : Type} [CommRing A] [CommRing T] [Algebra A T]

set_option maxRecDepth 2200 in
set_option maxHeartbeats 2400000 in
-- The affine associated-module comparison is the compatible composite of the two actual adjunctions.
/-- On the original whole affine sections, the adjoint of the actual
affine tensor frame sends an original coefficient to its literal
extension by (1) in the new associated line. -/
theorem affineTensorPullback_adjoint_top
    (f : CommRingCat.of A ⟶ CommRingCat.of T) (hf : f.hom = algebraMap A T)
    (M : ModuleCat.{0} A) (x : M) :
    let P := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
    let Q := ModuleCat.of T (T ⊗[A] M)
    let N := tilde (R := CommRingCat.of T) Q
    let a := P.homEquiv (tilde (R := CommRingCat.of A) M) N (affineTensorPullback f hf M).hom
    (affinePushforwardGlobalSectionsIso f).hom.app N
      ((moduleSpecΓFunctor (R := CommRingCat.of A)).map a
        ((tilde.isoTop (R := CommRingCat.of A) M).hom x)) =
        (tilde.isoTop (R := CommRingCat.of T) Q).hom ((1 : T) ⊗ₜ[A] x) := by
  let A₀ := CommRingCat.of A
  let T₀ := CommRingCat.of T
  let P := Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)
  let Q := ModuleCat.of T (T ⊗[A] M)
  let N := tilde (R := CommRingCat.of T) Q
  let E := (affineAssociatedModuleBaseChangeIso f).app M
  let b := affineCoefficientTensorIso f.hom hf M
  let d := (affineTensorPullback f hf M).hom
  let G := moduleSpecΓFunctor (R := T₀)
  let adjE := ModuleCat.extendRestrictScalarsAdj f.hom
  let adjT := tilde.adjunction (R := T₀)
  have hd : E.inv ≫ d = (tilde.functor T₀).map b.hom := by
    change E.inv ≫ E.hom ≫ (tilde.functor T₀).map b.hom = _
    rw [Iso.inv_hom_id_assoc]
  have h := affineAssociatedModuleBaseChange_homEquiv f M N d
  change ((tilde.adjunction (R := A₀)).comp P).homEquiv M N d ≫
      (affinePushforwardGlobalSectionsIso f).hom.app N =
    (adjE.comp adjT).homEquiv M N (E.inv ≫ d) at h
  rw [hd] at h
  have hr : (adjE.comp adjT).homEquiv M N ((tilde.functor T₀).map b.hom) =
      adjE.unit.app M ≫ (ModuleCat.restrictScalars f.hom).map
        (b.hom ≫ (tilde.isoTop (R := CommRingCat.of T) Q).hom) := by
    have hl : adjT.homEquiv _ _ ((tilde.functor T₀).map b.hom) =
        b.hom ≫ (tilde.isoTop (R := CommRingCat.of T) Q).hom := by
      rw [Adjunction.homEquiv_unit]
      exact tilde.toOpen_map_app b.hom ⊤
    change adjE.homEquiv M _ (adjT.homEquiv _ _ ((tilde.functor T₀).map b.hom)) = _
    rw [hl, Adjunction.homEquiv_unit]
  rw [hr] at h
  have ht := ConcreteCategory.congr_hom h x
  change (affinePushforwardGlobalSectionsIso f).hom.app N
      ((moduleSpecΓFunctor (R := A₀)).map (P.homEquiv (tilde (R := CommRingCat.of A) M) N d)
        ((tilde.isoTop (R := CommRingCat.of A) M).hom x)) =
      (tilde.isoTop (R := CommRingCat.of T) Q).hom (b.hom (adjE.unit.app M x)) at ht
  change (affinePushforwardGlobalSectionsIso f).hom.app N
      ((moduleSpecΓFunctor (R := A₀)).map (P.homEquiv (tilde (R := A₀) M) N d)
        ((tilde.isoTop (R := A₀) M).hom x)) =
      (tilde.isoTop (R := T₀) Q).hom ((1 : T) ⊗ₜ[A] x)
  rw [ht]
  exact congrArg (fun z : Q ↦ (tilde.isoTop (R := CommRingCat.of T) Q).hom z)
    (affineCoefficientTensorIso_hom_tmul f.hom hf M 1 x)



end WP.AlgebraicGeometry.MarkedCurves
