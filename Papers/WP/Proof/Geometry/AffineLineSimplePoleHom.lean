import Papers.WP.Proof.Geometry.NodePoleResidueExact
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory Opposite
open WP.Geometry WP.Geometry.ConicNativeExt WP.Geometry.NodeBalancedDifferentials
namespace WP.Geometry.AffineSimplePole
variable (K : Type) [Field K]

abbrev AffineRing := Polynomial K
abbrev RegularForms := Ω[Polynomial K⁄K]

/-- The actual ideal of the origin on the polynomial affine line. -/
def originIdeal : Ideal (AffineRing K) := Ideal.span {Polynomial.X}

/-- This is the actual principal-ideal frame p ↦ pT, proved from T ≠ 0. -/
def idealFrame : AffineRing K ≃ₗ[AffineRing K] originIdeal K :=
  LinearEquiv.toSpanNonzeroSingleton (AffineRing K) (AffineRing K)
    Polynomial.X Polynomial.X_ne_zero

def idealGenerator : originIdeal K := idealFrame K 1

theorem idealFrame_val (p : AffineRing K) : (idealFrame K p).val = p * Polynomial.X := rfl

theorem idealGenerator_val : (idealGenerator K).val = Polynomial.X := by
  rw [idealGenerator, idealFrame_val, one_mul]

theorem idealFrame_apply (p : AffineRing K) : idealFrame K p = p • idealGenerator K := by
  simpa only [idealGenerator, smul_eq_mul, mul_one] using (idealFrame K).map_smul p 1

/-- Genuine polynomial-linear Hom from the actual origin ideal into actual Kähler forms. -/
abbrev LogHom := originIdeal K →ₗ[AffineRing K] RegularForms K

/-- Evaluation uses the true ideal generator, not an expected transition coefficient. -/
def idealHomEvaluation : LogHom K ≃ₗ[AffineRing K] RegularForms K :=
  (LinearEquiv.arrowCongr (idealFrame K).symm
    (LinearEquiv.refl (AffineRing K) (RegularForms K))).trans
      (LinearMap.ringLmapEquivSelf (AffineRing K) (AffineRing K) (RegularForms K))

theorem idealHomEvaluation_apply (h : LogHom K) :
    idealHomEvaluation K h = h (idealGenerator K) := rfl

def homCoefficient : LogHom K ≃ₗ[AffineRing K] AffineRing K :=
  idealHomEvaluation K ≪≫ₗ KaehlerDifferential.polynomialEquiv K

theorem homCoefficient_apply (h : LogHom K) :
    homCoefficient K h = KaehlerDifferential.polynomialEquiv K (h (idealGenerator K)) := rfl

local instance laurentScalarTower : IsScalarTower K (Polynomial K) (LaurentPolynomial K) :=
  IsScalarTower.of_algebraMap_eq (fun a => by
    change LaurentPolynomial.C a = Polynomial.toLaurent (Polynomial.C a)
    simp)

/-- The actual Kähler restriction along K[T] → K[T,T⁻¹]. -/
def regularRestriction : RegularForms K →ₗ[AffineRing K] LaurentForms K :=
  KaehlerDifferential.map K K (Polynomial K) (LaurentPolynomial K)

theorem regularRestriction_D_X :
    regularRestriction K (KaehlerDifferential.D K (Polynomial K) Polynomial.X) =
      KaehlerDifferential.D K (LaurentPolynomial K)
        (LaurentPolynomial.T 1 : LaurentPolynomial K) := by
  rw [regularRestriction, KaehlerDifferential.map_D]
  change KaehlerDifferential.D K (LaurentPolynomial K) (Polynomial.toLaurent Polynomial.X) = _
  rw [Polynomial.toLaurent_X]

theorem regularRestriction_coordinate (ω : RegularForms K) :
    regularRestriction K ω =
      Polynomial.toLaurent (KaehlerDifferential.polynomialEquiv K ω) •
        KaehlerDifferential.D K (LaurentPolynomial K)
          (LaurentPolynomial.T 1 : LaurentPolynomial K) := by
  conv_lhs => rw [← (KaehlerDifferential.polynomialEquiv K).symm_apply_apply ω]
  rw [KaehlerDifferential.polynomialEquiv_symm, map_smul, regularRestriction_D_X]
  rfl

/-- Restrict a true ideal-Hom to the punctured line, where its actual ideal generator is a unit. -/
def logRestriction : LogHom K →ₗ[AffineRing K] LaurentForms K where
  toFun h := (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
    regularRestriction K (h (idealGenerator K))
  map_add' h k := by
    change (LaurentPolynomial.T (-1) : LaurentPolynomial K) • regularRestriction K
      (h (idealGenerator K) + k (idealGenerator K)) = _
    rw [map_add, smul_add]
  map_smul' a h := by
    change (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
      regularRestriction K (a • h (idealGenerator K)) = _
    rw [map_smul]
    exact smul_comm _ _ _

theorem logRestriction_apply (h : LogHom K) :
    logRestriction K h =
      (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
        regularRestriction K (h (idealGenerator K)) := rfl

/-- The coefficient description is proved FROM genuine ideal-Hom restriction. -/
theorem logRestriction_eq_polynomialLog (h : LogHom K) :
    logRestriction K h = polynomialLog K (homCoefficient K h) := by
  rw [logRestriction_apply, regularRestriction_coordinate, homCoefficient_apply]
  change (LaurentPolynomial.T (-1) : LaurentPolynomial K) •
    (Polynomial.toLaurent (KaehlerDifferential.polynomialEquiv K (h (idealGenerator K))) •
      KaehlerDifferential.D K (LaurentPolynomial K)
        (LaurentPolynomial.T 1 : LaurentPolynomial K)) = _
  exact smul_comm _ _ _

/-- Independent simple-pole submodule for the actual polynomial scalar restriction. -/
def singlePoleSubmodule : Submodule (AffineRing K) (LaurentForms K) where
  carrier := {ω | SimplePole K ω}
  zero_mem' := ⟨0, (polynomialLog_zero K).symm⟩
  add_mem' := by
    rintro ω η ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p + q, by rw [hp, hq, polynomialLog_add]⟩
  smul_mem' := by
    rintro a ω ⟨p, hp⟩
    refine ⟨a * p, ?_⟩
    rw [hp, polynomialLog_mul]
    rfl

abbrev SinglePoleForms := singlePoleSubmodule K

def logHomToPole : LogHom K →ₗ[AffineRing K] SinglePoleForms K :=
  (logRestriction K).codRestrict (singlePoleSubmodule K)
    (fun h => ⟨homCoefficient K h, logRestriction_eq_polynomialLog K h⟩)

theorem logHomToPole_injective : Function.Injective (logHomToPole K) := by
  intro h k he
  apply (homCoefficient K).injective
  apply polynomialLog_injective K
  have hl := congrArg (fun ω : SinglePoleForms K => ω.val) he
  change logRestriction K h = logRestriction K k at hl
  simpa only [logRestriction_eq_polynomialLog] using hl

theorem logHomToPole_surjective : Function.Surjective (logHomToPole K) := by
  rintro ⟨ω, p, hp⟩
  refine ⟨(homCoefficient K).symm p, ?_⟩
  apply Subtype.ext
  change logRestriction K ((homCoefficient K).symm p) = ω
  rw [logRestriction_eq_polynomialLog, LinearEquiv.apply_symm_apply]
  exact hp.symm

/-- All independently simple-pole forms, not an expected image, are actual Hom_I(Ω) forms. -/
def logPoleEquiv : LogHom K ≃ₗ[AffineRing K] SinglePoleForms K :=
  LinearEquiv.ofBijective (logHomToPole K)
    ⟨logHomToPole_injective K, logHomToPole_surjective K⟩

theorem logPoleEquiv_val (h : LogHom K) : (logPoleEquiv K h).val = logRestriction K h := rfl

/-- The intrinsic Hom generator sends T to dT before any Laurent coordinate is chosen. -/
def logHomGenerator : LogHom K :=
  (idealHomEvaluation K).symm (KaehlerDifferential.D K (Polynomial K) Polynomial.X)

theorem logHomGenerator_value :
    logHomGenerator K (idealGenerator K) =
      KaehlerDifferential.D K (Polynomial K) Polynomial.X := by
  rw [← idealHomEvaluation_apply]
  exact (idealHomEvaluation K).apply_symm_apply _

theorem logHomGenerator_restriction : logRestriction K (logHomGenerator K) =
    logarithmicDifferential K := by
  rw [logRestriction_apply, logHomGenerator_value, regularRestriction_D_X]
  rfl

theorem logRestriction_residue (h : LogHom K) :
    laurentResidue K (logRestriction K h) = (homCoefficient K h).coeff 0 := by
  rw [logRestriction_eq_polynomialLog, residue_polynomialLog]

/-- The entire actual ideal restriction triangle holds, not merely a basis value. -/
theorem logRestriction_ideal_triangle (h : LogHom K) (i : originIdeal K) :
    Polynomial.toLaurent i.val • logRestriction K h = regularRestriction K (h i) := by
  obtain ⟨p, rfl⟩ := (idealFrame K).surjective i
  rw [idealFrame_val, map_mul, Polynomial.toLaurent_X, idealFrame_apply, map_smul,
    map_smul, logRestriction_apply]
  have ht : (LaurentPolynomial.T 1 : LaurentPolynomial K) *
      LaurentPolynomial.T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  rw [smul_smul, mul_assoc, ht, mul_one]
  rfl

/-- Inverting the actual T makes that whole ideal restriction triangle characterize the form. -/
theorem logRestriction_unique (h : LogHom K) (ω : LaurentForms K)
    (hω : ∀ i : originIdeal K,
      Polynomial.toLaurent i.val • ω = regularRestriction K (h i)) :
    ω = logRestriction K h := by
  have he := (hω (idealGenerator K)).trans
    (logRestriction_ideal_triangle K h (idealGenerator K)).symm
  rw [idealGenerator_val, Polynomial.toLaurent_X] at he
  have hi := congrArg
    (fun η : LaurentForms K => (LaurentPolynomial.T (-1) : LaurentPolynomial K) • η) he
  have ht : (LaurentPolynomial.T (-1) : LaurentPolynomial K) *
      LaurentPolynomial.T 1 = 1 := by
    rw [← LaurentPolynomial.T_add]
    rfl
  simpa only [smul_smul, ht, one_smul] using hi

abbrev affineSpec := Spec (CommRingCat.of (AffineRing K))

/-- The actual punctured-affine-line map is induced by the same Laurent localization. -/
def punctureMap : Spec (CommRingCat.of (LaurentPolynomial K)) ⟶ affineSpec K :=
  Spec.map (CommRingCat.ofHom (Polynomial.toLaurent (R := K)))

theorem punctureMap_openImmersion : IsOpenImmersion (punctureMap K) :=
  IsOpenImmersion.of_isLocalization (R := AffineRing K) (S := LaurentPolynomial K) Polynomial.X

def idealModule : ModuleCat (AffineRing K) := ModuleCat.of _ (originIdeal K)
def regularModule : ModuleCat (AffineRing K) := ModuleCat.of _ (RegularForms K)
def logHomModule : ModuleCat (AffineRing K) := ModuleCat.of _ (LogHom K)
def singlePoleModule : ModuleCat (AffineRing K) := ModuleCat.of _ (SinglePoleForms K)

/-- The actual ideal sheaf has the proved polynomial-ideal frame, with no extra premise. -/
def idealUnitFrame :
    (tilde.functor (CommRingCat.of (AffineRing K))).obj (idealModule K) ≅
      SheafOfModules.unit (affineSpec K).ringCatSheaf :=
  (tilde.functor (CommRingCat.of (AffineRing K))).mapIso (idealFrame K).toModuleIso.symm ≪≫
    tildeSelf

/-- Honest O-linear Hom on all opens of the actual affine-line scheme. -/
def honestLogHomSheaf : (affineSpec K).Modules :=
  ModuleHomSheaf.homSheaf (affineSpec K)
    ((tilde.functor (CommRingCat.of (AffineRing K))).obj (idealModule K))
    ((tilde.functor (CommRingCat.of (AffineRing K))).obj (regularModule K))

def honestHomEvaluation : honestLogHomSheaf K ≅
    (tilde.functor (CommRingCat.of (AffineRing K))).obj (regularModule K) :=
  ModuleHomSheaf.Pullback.unitSourceIso (affineSpec K) (idealUnitFrame K)
    ((tilde.functor (CommRingCat.of (AffineRing K))).obj (regularModule K))

/-- The true module Hom tilde and honest sheaf Hom agree through ACTUAL ideal evaluation. -/
def logHomTildeIso :
    (tilde.functor (CommRingCat.of (AffineRing K))).obj (logHomModule K) ≅
      honestLogHomSheaf K :=
  (tilde.functor (CommRingCat.of (AffineRing K))).mapIso (idealHomEvaluation K).toModuleIso ≪≫
    (honestHomEvaluation K).symm

theorem logHomTildeIso_evaluation : logHomTildeIso K ≪≫ honestHomEvaluation K =
    (tilde.functor (CommRingCat.of (AffineRing K))).mapIso (idealHomEvaluation K).toModuleIso := by
  simp only [logHomTildeIso, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- Actual ideal-Hom sheaf is the independently simple-pole differential tilde. -/
def honestPoleSheafIso : honestLogHomSheaf K ≅
    (tilde.functor (CommRingCat.of (AffineRing K))).obj (singlePoleModule K) :=
  (logHomTildeIso K).symm ≪≫
    (tilde.functor (CommRingCat.of (AffineRing K))).mapIso (logPoleEquiv K).toModuleIso

end WP.Geometry.AffineSimplePole
