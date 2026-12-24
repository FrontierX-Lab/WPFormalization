import Papers.WP.Proof.Geometry.Node.ProjectiveNonzeroFibreSmooth

/-! Four labelled actual scheme sections of the same projective family.
They are sections over the whole original base. No disjointness or stability
is asserted: the two moving sections meet over T=1. -/
noncomputable section
namespace WP.Geometry.ProjectiveSmoothingSections
open Polynomial AlgebraicGeometry CategoryTheory
open scoped Polynomial.Bivariate WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [CommRing K] (b : Bool)

def infinitySection : Spec (CommRingCat.of (Polynomial K)) ⟶ ProjectiveSmoothing.totalScheme K :=
  Spec.map (CommRingCat.ofHom
    (Polynomial.aeval (0 : Polynomial K) : Polynomial (Polynomial K) →ₐ[Polynomial K]
      Polynomial K).toRingHom) ≫ ProjectiveZeroFiber.familyInfinityEmbedding K b

@[reassoc] theorem infinitySection_base : infinitySection K b ≫
    ProjectiveSmoothing.structureMorphism K = 𝟙 _ := by
  rw [infinitySection, Category.assoc, ProjectiveZeroFiber.familyInfinityEmbedding_base,
    ProjectiveInfinityZero.polynomialBase, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap (Polynomial K) (Polynomial (Polynomial K))) ≫
      CommRingCat.ofHom (Polynomial.aeval (0 : Polynomial K) : Polynomial (Polynomial K) →ₐ[Polynomial K]
        Polynomial K).toRingHom = 𝟙 (CommRingCat.of (Polynomial K)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro p
    exact (Polynomial.aeval (0 : Polynomial K) : Polynomial (Polynomial K) →ₐ[Polynomial K]
      Polynomial K).commutes p
  rw [h, Spec.map_id]

def movingPlaneMap : K[X][Y] →ₐ[K] Polynomial K :=
  Polynomial.eval₂AlgHom (Polynomial.aeval (if b then 1 else X))
    (if b then X else 1) (fun _ => Commute.all _ _)

@[simp] theorem movingPlaneMap_x : movingPlaneMap K b (NodeAlgebra.innerX K) =
    if b then 1 else X := by simp [movingPlaneMap, NodeAlgebra.innerX]

@[simp] theorem movingPlaneMap_y : movingPlaneMap K b (NodeAlgebra.outerY K) =
    if b then X else 1 := by simp [movingPlaneMap, NodeAlgebra.outerY]

theorem movingPlaneMap_parameter : (movingPlaneMap K b).comp (NodeSmoothing.parameterMap K) =
    AlgHom.id K (Polynomial K) := by
  apply Polynomial.algHom_ext
  change movingPlaneMap K b (NodeSmoothing.parameterMap K X) = X
  rw [NodeSmoothing.parameterMap_X, map_mul, movingPlaneMap_x, movingPlaneMap_y]
  cases b <;> simp

def movingSection : Spec (CommRingCat.of (Polynomial K)) ⟶ ProjectiveSmoothing.totalScheme K :=
  Spec.map (CommRingCat.ofHom (movingPlaneMap K b).toRingHom) ≫
    (ProjectiveSmoothing.zChartAffineIso K).inv ≫ (ProjectiveSmoothing.zChart K).ι

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem movingSection_base : movingSection K b ≫
    ProjectiveSmoothing.structureMorphism K = 𝟙 _ := by
  rw [movingSection, Category.assoc, Category.assoc, ProjectiveSmoothing.zChartAffineIso_base,
    ← Spec.map_comp]
  have h : CommRingCat.ofHom (NodeSmoothing.parameterMap K).toRingHom ≫
      CommRingCat.ofHom (movingPlaneMap K b).toRingHom = 𝟙 (CommRingCat.of (Polynomial K)) :=
    congrArg CommRingCat.ofHom (congrArg AlgHom.toRingHom (movingPlaneMap_parameter K b))
  rw [h, Spec.map_id]

def fourSections : Fin 4 →
    (Spec (CommRingCat.of (Polynomial K)) ⟶ ProjectiveSmoothing.totalScheme K) :=
  ![infinitySection K false, infinitySection K true, movingSection K false, movingSection K true]

@[reassoc] theorem fourSections_base (i : Fin 4) :
    fourSections K i ≫ ProjectiveSmoothing.structureMorphism K = 𝟙 _ := by
  fin_cases i
  · exact infinitySection_base K false
  · exact infinitySection_base K true
  · exact movingSection_base K false
  · exact movingSection_base K true

@[reassoc] theorem fourSections_ground (i : Fin 4) :
    fourSections K i ≫ ProjectiveSmoothing.groundMorphism K =
      Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) := by
  rw [ProjectiveSmoothing.groundMorphism, fourSections_base_assoc]

def complexFourSections : Fin 4 →
    (Spec (CommRingCat.of (Polynomial ℂ)) ⟶ ProjectiveSmoothing.totalScheme ℂ) := fourSections ℂ

theorem complexFourSections_base (i : Fin 4) :
    complexFourSections i ≫ ProjectiveSmoothing.structureMorphism ℂ = 𝟙 _ :=
  fourSections_base ℂ i

end WP.Geometry.ProjectiveSmoothingSections
