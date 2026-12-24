import Papers.WP.Proof.Geometry.Node.ProjectiveScalarFibreCharts
import Papers.WP.Proof.Geometry.Node.ProjectiveZeroInfinityComparison

/-! The actual infinity charts of a categorical scalar fibre are base changes
of the original polynomial B-chart maps, hence are smooth over K. -/
noncomputable section
namespace WP.Geometry.ProjectiveScalarFibre
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing
variable (K : Type*) [Field K] (c : K) (b : Bool)

abbrev InfinityChart := pullback (toTotal K c) (ProjectiveZeroFiber.familyInfinityEmbedding K b)
def infinityToFibre : InfinityChart K c b ⟶ Fibre K c := pullback.fst _ _
def infinityToPolynomial : InfinityChart K c b ⟶
    Spec (CommRingCat.of (Polynomial (Polynomial K))) := pullback.snd _ _

scoped instance infinityToFibre_open : IsOpenImmersion (infinityToFibre K c b) := by
  dsimp only [infinityToFibre]
  infer_instance
open scoped WP.Geometry.ProjectiveScalarFibre

@[reassoc] theorem infinityChart_square : infinityToFibre K c b ≫ toTotal K c =
    infinityToPolynomial K c b ≫ ProjectiveZeroFiber.familyInfinityEmbedding K b :=
  pullback.condition

theorem infinityChart_isPullback : IsPullback (infinityToPolynomial K c b)
    (infinityToFibre K c b ≫ structureMorphism K c)
      (ProjectiveInfinityZero.polynomialBase K) (scalarPoint K c) := by
  have h := (IsPullback.of_hasPullback (toTotal K c)
    (ProjectiveZeroFiber.familyInfinityEmbedding K b)).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K) (scalarPoint K c))
  change IsPullback (infinityToPolynomial K c b)
    (infinityToFibre K c b ≫ structureMorphism K c)
      (ProjectiveZeroFiber.familyInfinityEmbedding K b ≫
        ProjectiveSmoothing.structureMorphism K) (scalarPoint K c) at h
  rw [ProjectiveZeroFiber.familyInfinityEmbedding_base] at h
  exact h

abbrev PolynomialFibre := pullback (ProjectiveInfinityZero.polynomialBase K) (scalarPoint K c)
def infinityPolynomialFibreIso : InfinityChart K c b ≅ PolynomialFibre K c :=
  (infinityChart_isPullback K c b).isoPullback

@[reassoc] theorem infinityPolynomialFibreIso_hom_fst : (infinityPolynomialFibreIso K c b).hom ≫
    pullback.fst (ProjectiveInfinityZero.polynomialBase K) (scalarPoint K c) =
      infinityToPolynomial K c b := (infinityChart_isPullback K c b).isoPullback_hom_fst

@[reassoc] theorem infinityPolynomialFibreIso_hom_snd : (infinityPolynomialFibreIso K c b).hom ≫
    pullback.snd (ProjectiveInfinityZero.polynomialBase K) (scalarPoint K c) =
      infinityToFibre K c b ≫ structureMorphism K c :=
  (infinityChart_isPullback K c b).isoPullback_hom_snd

theorem polynomialBase_smooth : Smooth (ProjectiveInfinityZero.polynomialBase K) := by
  have hs : Algebra.Smooth (Polynomial K) (Polynomial (Polynomial K)) := {}
  exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr hs)

theorem infinityChart_smooth : Smooth (infinityToFibre K c b ≫ structureMorphism K c) :=
  MorphismProperty.of_isPullback (P := @Smooth) (infinityChart_isPullback K c b)
    (polynomialBase_smooth K)

def infinityOpen : (Fibre K c).Opens :=
  toTotal K c ⁻¹ᵁ ProjectiveZeroFiber.familyInfinityOpen K b

theorem infinityToFibre_range : (infinityToFibre K c b).opensRange = infinityOpen K c b := by
  change (pullback.fst (toTotal K c)
    (ProjectiveZeroFiber.familyInfinityEmbedding K b)).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyInfinityEmbedding_range]
  rfl

end WP.Geometry.ProjectiveScalarFibre
