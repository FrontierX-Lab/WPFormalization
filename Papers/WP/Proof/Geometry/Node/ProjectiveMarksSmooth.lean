import Papers.WP.Proof.Geometry.Node.ProjectiveMarksDisjoint
import Mathlib.AlgebraicGeometry.Noetherian

/-! All four actual marks lie in the relative smooth locus of the same
base-changed family, via the genuine X/Y polynomial charts. -/
noncomputable section
namespace WP.Geometry.ProjectiveMarkedSmoothing
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ProjectiveSmoothingSections
open scoped WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveZeroFiber
variable (K : Type*) [Field K]

theorem original_locallyOfFinitePresentation :
    LocallyOfFinitePresentation (ProjectiveSmoothing.structureMorphism K) := by
  let : IsProper (ProjectiveSmoothing.structureMorphism K) :=
    ProjectiveSmoothing.structureMorphism_proper K
  have : LocallyOfFiniteType (ProjectiveSmoothing.structureMorphism K) := inferInstance
  exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr this

scoped instance family_locallyOfFinitePresentation : LocallyOfFinitePresentation (structureMorphism K) := by
  let : LocallyOfFinitePresentation (ProjectiveSmoothing.structureMorphism K) :=
    original_locallyOfFinitePresentation K
  change LocallyOfFinitePresentation (pullback.snd _ _)
  infer_instance
open scoped WP.Geometry.ProjectiveMarkedSmoothing

abbrev SmoothChart (b : Bool) := pullback (toTotal K) (ProjectiveZeroFiber.familyInfinityEmbedding K b)
def smoothChartToFamily (b : Bool) : SmoothChart K b ⟶ Family K := pullback.fst _ _
def smoothChartToPolynomial (b : Bool) : SmoothChart K b ⟶
    Spec (CommRingCat.of (Polynomial (Polynomial K))) := pullback.snd _ _

scoped instance smoothChartToFamily_open (b : Bool) :
    IsOpenImmersion (smoothChartToFamily K b) := by
  dsimp only [smoothChartToFamily]
  infer_instance
open scoped WP.Geometry.ProjectiveMarkedSmoothing

theorem smoothChart_isPullback (b : Bool) : IsPullback (smoothChartToPolynomial K b)
    (smoothChartToFamily K b ≫ structureMorphism K)
      (ProjectiveInfinityZero.polynomialBase K) (baseEmbedding K) := by
  have h := (IsPullback.of_hasPullback (toTotal K)
    (ProjectiveZeroFiber.familyInfinityEmbedding K b)).flip.paste_vert
      (IsPullback.of_hasPullback (ProjectiveSmoothing.structureMorphism K) (baseEmbedding K))
  change IsPullback (smoothChartToPolynomial K b)
    (smoothChartToFamily K b ≫ structureMorphism K)
      (ProjectiveZeroFiber.familyInfinityEmbedding K b ≫ ProjectiveSmoothing.structureMorphism K)
        (baseEmbedding K) at h
  rw [ProjectiveZeroFiber.familyInfinityEmbedding_base] at h
  exact h

theorem smoothChart_smooth (b : Bool) : Smooth (smoothChartToFamily K b ≫ structureMorphism K) :=
  MorphismProperty.of_isPullback (P := @Smooth) (smoothChart_isPullback K b)
    (ProjectiveScalarFibre.polynomialBase_smooth K)

theorem smoothChart_range (b : Bool) : (smoothChartToFamily K b).opensRange =
    toTotal K ⁻¹ᵁ ProjectiveZeroFiber.familyInfinityOpen K b := by
  change (pullback.fst (toTotal K) (ProjectiveZeroFiber.familyInfinityEmbedding K b)).opensRange = _
  rw [Scheme.Hom.opensRange_pullbackFst, ProjectiveZeroFiber.familyInfinityEmbedding_range]

theorem smoothChart_range_le_smoothLocus (b : Bool) :
    (smoothChartToFamily K b).opensRange ≤ (structureMorphism K).smoothLocus := by
  let : Smooth (smoothChartToFamily K b ≫ structureMorphism K) := smoothChart_smooth K b
  rintro x ⟨y, rfl⟩
  change y ∈ smoothChartToFamily K b ⁻¹ᵁ (structureMorphism K).smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  trivial

def markChart : Fin 4 → Bool := ![false, true, true, false]

theorem mark_preimage_smoothChart (i : Fin 4) :
    mark K i ⁻¹ᵁ (smoothChartToFamily K (markChart i)).opensRange = ⊤ := by
  rw [smoothChart_range, ← Scheme.Hom.comp_preimage, mark_fst, Scheme.Hom.comp_preimage]
  fin_cases i
  · change baseEmbedding K ⁻¹ᵁ (infinitySection K false ⁻¹ᵁ ProjectiveSmoothing.standardChart K 0) = _
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]
  · change baseEmbedding K ⁻¹ᵁ (infinitySection K true ⁻¹ᵁ ProjectiveSmoothing.standardChart K 1) = _
    rw [infinitySection_preimage_chart]
    simp [ProjectiveNodeComponents.activeIndex]
  · change baseEmbedding K ⁻¹ᵁ (movingSection K false ⁻¹ᵁ
      ProjectiveSmoothing.standardChart K (ProjectiveNodeComponents.killedIndex false)) = _
    rw [movingSection_preimage_smooth, Scheme.Hom.preimage_top]
  · change baseEmbedding K ⁻¹ᵁ (movingSection K true ⁻¹ᵁ
      ProjectiveSmoothing.standardChart K (ProjectiveNodeComponents.killedIndex true)) = _
    rw [movingSection_preimage_smooth, Scheme.Hom.preimage_top]

theorem marks_preimage_smoothLocus (i : Fin 4) :
    mark K i ⁻¹ᵁ (structureMorphism K).smoothLocus = ⊤ := by
  have h := (mark K i).preimage_mono (smoothChart_range_le_smoothLocus K (markChart i))
  rw [mark_preimage_smoothChart] at h
  exact top_unique h

theorem marks_formallySmooth_stalk (i : Fin 4) (x : OpenBase K) :
    ((structureMorphism K).stalkMap (mark K i x)).hom.FormallySmooth := by
  apply Scheme.Hom.mem_smoothLocus.mp
  change x ∈ mark K i ⁻¹ᵁ (structureMorphism K).smoothLocus
  rw [marks_preimage_smoothLocus]
  trivial

theorem complexMarks_disjoint (i j : Fin 4) (hij : i ≠ j) :
    Disjoint (Set.range (mark ℂ i)) (Set.range (mark ℂ j)) := marks_disjoint ℂ i j hij

theorem complexMarks_preimage_smoothLocus (i : Fin 4) :
    mark ℂ i ⁻¹ᵁ (structureMorphism ℂ).smoothLocus = ⊤ := marks_preimage_smoothLocus ℂ i

end WP.Geometry.ProjectiveMarkedSmoothing
