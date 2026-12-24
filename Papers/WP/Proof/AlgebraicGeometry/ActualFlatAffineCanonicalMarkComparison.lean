import Papers.WP.Proof.AlgebraicGeometry.ActualClosedMarkGlobalLift
import Papers.WP.Proof.AlgebraicGeometry.IdealDualCanonicalMarkFlatQuotient

/-! The actual affine marked section and its original flat changed quotient choose the same point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} [IsLocallyNoetherian X]
    (σ : Y ⟶ X) [IsClosedImmersion σ] (U : X.affineOpens)

private abbrev W := σ ⁻¹ᵁ U.val
private abbrev R := Γ(Y, W σ U)
private abbrev A := Γ(X, U.val)
private abbrev I := σ.ker.ideal U

variable {S B : Type} [CommRing S] [CommRing B] [Algebra (A U) S] [Module.Flat (A U) S]
  (ρ : R σ U →+* B) (δ : S →+* B)

private abbrev J := (I σ U).map (algebraMap (A U) S)
private abbrev hW := U.property.preimage σ

/-- The actual affine ground lift of the local original marking. -/
def actualAffineMarkGroundLift : Spec (CommRingCat.of B) ⟶ (W σ U).toScheme :=
  Spec.map (CommRingCat.ofHom ρ) ≫ (hW σ U).isoSpec.inv

omit [IsLocallyNoetherian X] [Module.Flat (A U) S] in
private theorem actualAffineMarkGroundLift_quotient
    (hJ : J (S := S) σ U ≤ RingHom.ker δ)
    (hRead : δ.comp (algebraMap (A U) S) = ρ.comp (σ.app U.val).hom) :
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (J (S := S) σ U) δ hJ)) ≫
      Spec.map (CommRingCat.ofHom (idealDualClosedMarkBaseMap (S := S) (I σ U))) =
    actualAffineMarkGroundLift σ U ρ ≫ (actualClosedMarkAffineQuotientIso σ U).hom := by
  let Q := (actualClosedMarkAffineQuotient σ U).toCommRingCatIso
  change Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (J (S := S) σ U) δ hJ)) ≫
    Spec.map (CommRingCat.ofHom (idealDualClosedMarkBaseMap (S := S) (I σ U))) =
      (Spec.map (CommRingCat.ofHom ρ) ≫ (hW σ U).isoSpec.inv) ≫ (hW σ U).isoSpec.hom ≫ Spec.map Q.hom
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change δ (algebraMap (A U) S r) =
    ρ (actualClosedMarkAffineQuotient σ U (Ideal.Quotient.mk (I σ U) r))
  rw [actualClosedMarkAffineQuotient_mk]
  exact RingHom.congr_fun hRead r

/-- The actual canonical quotient section after flat affine change agrees with
its original affine mark on the same closed marking scheme. -/
theorem actualFlatAffineCanonicalMarkComparison
    (hJ : J (S := S) σ U ≤ RingHom.ker δ)
    (hRead : δ.comp (algebraMap (A U) S) = ρ.comp (σ.app U.val).hom)
    (e : IdealDualCoefficientCokernel (I σ U) ≃ₗ[A U ⧸ I σ U] A U ⧸ I σ U) :
    letI : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
    letI : Module.FinitePresentation (A U) (I σ U) := Module.finitePresentation_of_finite _ _
    let E := idealDualCanonicalLineFlat (I σ U) S e
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (J (S := S) σ U) δ hJ)) ≫
      idealDualCanonicalMark (J (S := S) σ U) E) ≫ idealDualFlatProjRestriction (I σ U) =
      actualAffineMarkGroundLift σ U ρ ≫ actualClosedMarkToAffineProj σ U e := by
  let : IsNoetherianRing (A U) := IsLocallyNoetherian.component_noetherian U
  let : Module.FinitePresentation (A U) (I σ U) := Module.finitePresentation_of_finite _ _
  dsimp only
  rw [Category.assoc, idealDualCanonicalMark_flatNaturality (I σ U) e _, ← Category.assoc,
    actualAffineMarkGroundLift_quotient σ U ρ δ hJ hRead, Category.assoc]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
