import Papers.WP.Proof.AlgebraicGeometry.ActualAlgebraBaseChangeThreeCharts
import Mathlib.Algebra.Polynomial.Laurent

/-! Genuine Laurent intersections in the original arbitrary-ring pullback.
Only existing open-immersion/pullback constructions are used; the central map is an actual lift. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open Polynomial _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry
namespace WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
universe u
variable (K L : Type u) [Field K] [CommRing L] (ρ : Polynomial K →+* L)

def laurentToPolynomial : Spec (CommRingCat.of (LaurentPolynomial L)) ⟶
    Spec (CommRingCat.of (Polynomial L)) := Spec.map (CommRingCat.ofHom Polynomial.toLaurent)

scoped instance laurentToPolynomial_open : IsOpenImmersion (laurentToPolynomial L) :=
  IsOpenImmersion.of_isLocalization (X : Polynomial L)
open scoped WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

theorem laurentToPolynomial_range : (laurentToPolynomial L).opensRange =
    PrimeSpectrum.basicOpen (X : Polynomial L) := by
  rw [SetLike.ext'_iff]
  exact PrimeSpectrum.localization_away_comap_range (LaurentPolynomial L) X

theorem polynomialChart_preimage_z (b : Bool) :
    BaseChange.polynomialChart K L ρ b ⁻¹ᵁ BaseChange.chartOpen K L ρ 2 =
      PrimeSpectrum.basicOpen (X : Polynomial L) := by
  have hz : BaseChange.scalarCoordinates K L ρ b 2 = X := by
    cases b <;> rfl
  exact (BaseChange.polynomialChart_preimage_standard K L ρ b 2).trans
    (congrArg PrimeSpectrum.basicOpen hz)

def laurentChart (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial L)) ⟶
    BaseChange.Fibre K L ρ := laurentToPolynomial L ≫ BaseChange.polynomialChart K L ρ b

scoped instance laurentChart_open (b : Bool) : IsOpenImmersion (laurentChart K L ρ b) := by
  dsimp only [laurentChart]
  infer_instance
open scoped WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

@[reassoc] theorem laurentChart_ground (b : Bool) : laurentChart K L ρ b ≫
    BaseChange.structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (LaurentPolynomial L))) := by
  rw [laurentChart, Category.assoc, BaseChange.polynomialChart_ground,
    laurentToPolynomial, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact Polynomial.toLaurent_C a

@[reassoc] theorem laurentChart_total (b : Bool) : laurentChart K L ρ b ≫
    BaseChange.toTotal K L ρ = laurentToPolynomial L ≫
      Spec.map (CommRingCat.ofHom (BaseChange.coefficientEvaluation K L ρ)) ≫
        ProjectiveZeroFiber.familyInfinityEmbedding K b := by
  rw [laurentChart, Category.assoc, BaseChange.polynomialChart_total]

@[reassoc] theorem laurentChart_K (b : Bool) : laurentChart K L ρ b ≫
    BaseChange.toTotal K L ρ ≫ ProjectiveSmoothing.groundMorphism K =
      Spec.map (CommRingCat.ofHom ((algebraMap L (LaurentPolynomial L)).comp
        (BaseChange.groundMap K L ρ))) := by
  rw [BaseChange.ground_square, laurentChart_ground_assoc, ← Spec.map_comp]
  rfl

theorem laurentChart_range (b : Bool) : (laurentChart K L ρ b).opensRange =
    BaseChange.infinityOpen K L ρ b ⊓ BaseChange.chartOpen K L ρ 2 := by
  change (laurentToPolynomial L ≫ BaseChange.polynomialChart K L ρ b).opensRange = _
  rw [Scheme.Hom.opensRange_comp, laurentToPolynomial_range,
    ← polynomialChart_preimage_z K L ρ b, Scheme.Hom.image_preimage_eq_opensRange_inf,
    BaseChange.polynomialChart_range]

theorem zToFibre_range : (BaseChange.zToFibre K L ρ).opensRange =
    BaseChange.chartOpen K L ρ 2 := by
  change (pullback.fst (BaseChange.toTotal K L ρ)
    (ProjectiveZeroFiber.familyZEmbedding K)).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyZEmbedding_range]
  rfl

def laurentToZ (b : Bool) : Spec (CommRingCat.of (LaurentPolynomial L)) ⟶
    BaseChange.ZChart K L ρ :=
  IsOpenImmersion.lift (BaseChange.zToFibre K L ρ) (laurentChart K L ρ b) (by
    rw [← Scheme.Hom.coe_opensRange, ← Scheme.Hom.coe_opensRange,
      zToFibre_range, laurentChart_range]
    exact inf_le_right)

@[reassoc] theorem laurentToZ_fac (b : Bool) : laurentToZ K L ρ b ≫
    BaseChange.zToFibre K L ρ = laurentChart K L ρ b := IsOpenImmersion.lift_fac _ _ _

theorem laurentIntersection_isPullback (b : Bool) : IsPullback (laurentToPolynomial L)
    (laurentToZ K L ρ b) (BaseChange.polynomialChart K L ρ b)
      (BaseChange.zToFibre K L ρ) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _
    (by rw [laurentToZ_fac]; rfl)
  rw [zToFibre_range, polynomialChart_preimage_z, laurentToPolynomial_range]

def laurentIntersectionIso (b : Bool) :
    pullback (BaseChange.polynomialChart K L ρ b) (BaseChange.zToFibre K L ρ) ≅
      Spec (CommRingCat.of (LaurentPolynomial L)) :=
  (laurentIntersection_isPullback K L ρ b).isoPullback.symm

@[reassoc] theorem laurentIntersectionIso_inv_fst (b : Bool) :
    (laurentIntersectionIso K L ρ b).inv ≫
    pullback.fst (BaseChange.polynomialChart K L ρ b) (BaseChange.zToFibre K L ρ) =
      laurentToPolynomial L := (laurentIntersection_isPullback K L ρ b).isoPullback_hom_fst
@[reassoc] theorem laurentIntersectionIso_inv_snd (b : Bool) :
    (laurentIntersectionIso K L ρ b).inv ≫
    pullback.snd (BaseChange.polynomialChart K L ρ b) (BaseChange.zToFibre K L ρ) =
      laurentToZ K L ρ b := (laurentIntersection_isPullback K L ρ b).isoPullback_hom_snd

@[reassoc] theorem laurentToZ_ground (b : Bool) : laurentToZ K L ρ b ≫
    BaseChange.zToFibre K L ρ ≫ BaseChange.structureMorphism K L ρ =
      Spec.map (CommRingCat.ofHom (algebraMap L (LaurentPolynomial L))) := by
  rw [laurentToZ_fac_assoc, laurentChart_ground]

@[reassoc] theorem laurentToZ_total (b : Bool) : laurentToZ K L ρ b ≫
    BaseChange.zToPlane K L ρ ≫ ProjectiveZeroFiber.familyZEmbedding K =
      laurentChart K L ρ b ≫ BaseChange.toTotal K L ρ := by
  rw [← BaseChange.zChart_square, laurentToZ_fac_assoc]

theorem quotientChart_preimage_laurentRange (b : Bool) :
    BaseChange.quotientChart K L ρ ⁻¹ᵁ (laurentChart K L ρ b).opensRange =
      PrimeSpectrum.basicOpen (BaseChange.quotientCoordinates K L ρ
        (ProjectiveNodeComponents.activeIndex b)) := by
  rw [laurentChart_range, Scheme.Hom.preimage_inf]
  change BaseChange.quotientChart K L ρ ⁻¹ᵁ BaseChange.chartOpen K L ρ
    (ProjectiveNodeComponents.activeIndex b) ⊓
      BaseChange.quotientChart K L ρ ⁻¹ᵁ BaseChange.chartOpen K L ρ 2 = _
  rw [BaseChange.quotientChart_preimage_standard,
    BaseChange.quotientChart_preimage_standard]
  have hz : BaseChange.quotientCoordinates K L ρ 2 = 1 := rfl
  rw [hz, PrimeSpectrum.basicOpen_one, inf_top_eq]

end WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps
