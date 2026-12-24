import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageDominance
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyCartesian
import Mathlib.RingTheory.Localization.FractionRing

/-! Uniqueness of marked isomorphisms on the original flat families over
an affine base from their values after injective scalar change. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual Cartesian projection of a flat scheme along injective
ground coefficients is scheme-theoretically dominant. -/
theorem actualFlatAffineScalarProjection_schemeTheoreticallyDominant
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of R)} [Flat p]
    {q : Y ⟶ Spec (CommRingCat.of K)} {j : Y ⟶ X}
    (H : IsPullback j q p (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (hi : Function.Injective (algebraMap R K)) : IsSchemeTheoreticallyDominant j := by
  let : QuasiCompact j := MorphismProperty.of_isPullback H.flip
    (inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R K)))))
  refine ⟨?_⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (fun U : X.affineOpens ↦ U)
      (iSup_affineOpens_eq_top X)
  intro U
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    (actualFlatAffineSections_app_injective H hi U.1 U.2)

/-- Two candidate isomorphisms of the original marked families agree
as soon as their actual Cartesian scalar changes agree. -/
theorem actualMarkedFamilyIso_cartesian_injective_of_injectiveAffineScalar
    {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {X Y : Scheme.{0}} {n : ℕ}
    (p : X ⟶ Spec (CommRingCat.of R)) [Flat p]
    (q : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (s : Fin n → (Spec (CommRingCat.of R) ⟶ X))
    (t : Fin n → (Spec (CommRingCat.of R) ⟶ Y))
    (hs : ∀ i, s i ≫ p = 𝟙 _) (ht : ∀ i, t i ≫ q = 𝟙 _)
    (hi : Function.Injective (algebraMap R K)) :
    Function.Injective (fun a : MarkedFamilyIso p q s t ↦
      a.cartesian (Spec.map (CommRingCat.ofHom (algebraMap R K))) hs ht) := by
  intro a b hab
  let f := Spec.map (CommRingCat.ofHom (algebraMap R K))
  let : IsSchemeTheoreticallyDominant (pullback.fst p f) :=
    actualFlatAffineScalarProjection_schemeTheoreticallyDominant (IsPullback.of_hasPullback p f) hi
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply actual_eq_of_schemeTheoreticallyDominant_over_isSeparated (pullback.fst p f) q
      a.iso.hom b.iso.hom (a.hom_over.trans b.hom_over.symm)
  rw [← MarkedFamilyIso.cartesian_hom_fst a f hs ht,
    ← MarkedFamilyIso.cartesian_hom_fst b f hs ht]
  exact congrArg (fun u ↦ u.iso.hom ≫ pullback.fst q f) hab

/-- Over an affine integral base any extension of an actual marked
generic-fibre isomorphism between the original families is unique. -/
theorem actualMarkedFamilyIso_generic_subsingleton_extensions
    {R : Type} [CommRing R] [IsDomain R] {X Y : Scheme.{0}} {n : ℕ}
    (p : X ⟶ Spec (CommRingCat.of R)) [Flat p]
    (q : Y ⟶ Spec (CommRingCat.of R)) [IsSeparated q]
    (s : Fin n → (Spec (CommRingCat.of R) ⟶ X))
    (t : Fin n → (Spec (CommRingCat.of R) ⟶ Y))
    (hs : ∀ i, s i ≫ p = 𝟙 _) (ht : ∀ i, t i ≫ q = 𝟙 _) :
    let f := Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
    ∀ u : MarkedFamilyIso (pullback.snd p f) (pullback.snd q f)
      (cartesianMarks p f s hs) (cartesianMarks q f t ht),
      Subsingleton {a : MarkedFamilyIso p q s t // a.cartesian f hs ht = u} := by
  intro f u
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  exact actualMarkedFamilyIso_cartesian_injective_of_injectiveAffineScalar p q s t hs ht
    (IsFractionRing.injective R (FractionRing R)) (a.2.trans b.2.symm)

end WP.AlgebraicGeometry.MarkedCurves
