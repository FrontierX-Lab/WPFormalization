import Papers.WP.Proof.Geometry.Node.ProjectiveNodeComponentCharts
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The genuine coproduct of two P¹ schemes and the same conic morphism
induced by the two fixed closed component maps. -/
noncomputable section
namespace WP.Geometry.ProjectiveBranchCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents

variable (K : Type*) [CommRing K]

abbrev Source : Scheme := projectiveLine K ⨿ projectiveLine K

def coverMorphism : Source K ⟶ ProjectiveNode.conic K :=
  coprod.desc (componentMorphism K false) (componentMorphism K true)

@[simp] theorem inl_cover : (coprod.inl : projectiveLine K ⟶ Source K) ≫ coverMorphism K =
    componentMorphism K false := coprod.inl_desc _ _

@[simp] theorem inr_cover : (coprod.inr : projectiveLine K ⟶ Source K) ≫ coverMorphism K =
    componentMorphism K true := coprod.inr_desc _ _

theorem coverMorphism_finite : IsFinite (coverMorphism K) := by
  let : IsClosedImmersion (componentMorphism K false) := componentMorphism_isClosedImmersion K false
  let : IsClosedImmersion (componentMorphism K true) := componentMorphism_isClosedImmersion K true
  dsimp only [coverMorphism]
  infer_instance

theorem coverMorphism_proper : IsProper (coverMorphism K) := by
  let : IsFinite (coverMorphism K) := coverMorphism_finite K
  infer_instance

theorem coverMorphism_surjective : Function.Surjective (coverMorphism K) := by
  intro p
  have hp : p ∈ Set.range (componentMorphism K false) ∪ Set.range (componentMorphism K true) := by
    rw [componentMorphism_cover]
    trivial
  rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · refine ⟨(coprod.inl : projectiveLine K ⟶ Source K) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, inl_cover]
  · refine ⟨(coprod.inr : projectiveLine K ⟶ Source K) x, ?_⟩
    rw [← Scheme.Hom.comp_apply, inr_cover]

def groundMorphism : Source K ⟶ Spec (CommRingCat.of K) :=
  coverMorphism K ≫ ProjectiveNode.structureMorphism K

def complexCoverMorphism : Source ℂ ⟶ ProjectiveNode.complexConic := coverMorphism ℂ

theorem complexCover_finite : IsFinite complexCoverMorphism := coverMorphism_finite ℂ

theorem complexCover_proper : IsProper complexCoverMorphism := coverMorphism_proper ℂ

end WP.Geometry.ProjectiveBranchCover
