import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.HarmonicCorrectionAlgebra
import Papers.WP.Proof.Geometry.HyperbolicClassDisplacement

/-! Specialization to the ORIGINAL primitive class. The original period
injectivity constructs the simple loop, its deck and its lift; the embedded
cyclic collar is identified with its actual ambient metric tube. -/

noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]

omit [DiscreteTopology Gamma] in
theorem original_class_deck_length (c : Classes.Primitive Gamma) :
    translationLength (classDeck Gamma c) = Classes.length Gamma c :=
  (representedAxis_period_eq Gamma (Classes.representative Gamma c) (classDeck Gamma c)
    ((deckEquiv Gamma).apply_symm_apply _).symm).symm

omit [DiscreteTopology Gamma] in
theorem original_class_loop_simple (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) :
    (primitiveLoop Gamma (Classes.representative Gamma c)).Simple := by
  intro s hs' t ht' he
  change (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < 1 at hs'
  change (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < 1 at ht'
  have hs0 : (s : ℝ) * Classes.length Gamma c ∈ Ico 0 (Classes.length Gamma c) :=
    ⟨mul_nonneg hs'.1 (Classes.length_pos Gamma c).le,
      by simpa using mul_lt_mul_of_pos_right hs'.2 (Classes.length_pos Gamma c)⟩
  have ht0 : (t : ℝ) * Classes.length Gamma c ∈ Ico 0 (Classes.length Gamma c) :=
    ⟨mul_nonneg ht'.1 (Classes.length_pos Gamma c).le,
      by simpa using mul_lt_mul_of_pos_right ht'.2 (Classes.length_pos Gamma c)⟩
  exact Subtype.ext (mul_right_cancel₀ (Classes.length_pos Gamma c).ne' (hs hs0 ht0 he))

theorem actual_standard_cyclic_collar_eq_classCollar (c : Classes.Primitive Gamma) :
    let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
    actualStandardCyclicCollarImage Gamma (classDeck Gamma c) (classDeck_hyperbolic Gamma c) =
      classCollar Gamma c := by
  let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  let := cyclic_isCancelSMul (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  have he : actualStandardCyclicCollarImage Gamma (classDeck Gamma c)
      (classDeck_hyperbolic Gamma c) = cyclicInclusion Gamma (classDeck Gamma c) ''
        cyclicTube (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
          (Real.arsinh (1 / Real.sinh (translationLength (classDeck Gamma c) / 2))) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  dsimp only
  rw [he, image_cyclicTube]
  have ht := representedAxis_projected_trace_eq Gamma (Classes.representative Gamma c)
    (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
    ((deckEquiv Gamma).apply_symm_apply _).symm
  change _ = {y | infDist y
    (OrbitSurface.projection Gamma '' range (Classes.representative Gamma c).axis) < _}
  rw [ht, original_class_deck_length]

open Classical in
def actualPrimitiveEmbeddedHarmonic (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (R : ℝ) (p q : ℂ)
    (y : classCollar Gamma c) : ℂ :=
  let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  actualEmbeddedHarmonicTrial Gamma (primitiveLoop Gamma (Classes.representative Gamma c))
    (original_class_loop_simple Gamma c hs) (primitiveLift Gamma (Classes.representative Gamma c))
    (fun _ => rfl) (classDeck Gamma c) (primitiveLift_endpoints Gamma _)
    (classDeck_hyperbolic Gamma c) R p q
    ⟨y.val, (actual_standard_cyclic_collar_eq_classCollar Gamma c).symm ▸ y.property⟩

theorem actualPrimitiveEmbeddedHarmonic_continuous (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (R : ℝ) (hR : 0 < R) (p q : ℂ) :
    Continuous (actualPrimitiveEmbeddedHarmonic Gamma c hs R p q) := by
  let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  exact (actualEmbeddedHarmonicTrial_continuous Gamma
    (primitiveLoop Gamma (Classes.representative Gamma c)) (original_class_loop_simple Gamma c hs)
    (primitiveLift Gamma (Classes.representative Gamma c)) (fun _ => rfl) (classDeck Gamma c)
    (primitiveLift_endpoints Gamma _) (classDeck_hyperbolic Gamma c) R hR p q).comp
      (continuous_subtype_val.subtype_mk _)

theorem actualPrimitiveEmbeddedHarmonic_frame (c : Classes.Primitive Gamma)
    (hs : InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c))) (R : ℝ) (p q : ℂ) (x : Plane)
    (hx : |x.1| < Real.arsinh (1 / Real.sinh (Classes.length Gamma c / 2))) :
    ∀ hmem, actualPrimitiveEmbeddedHarmonic Gamma c hs R p q
        ⟨OrbitSurface.projection Gamma ((actualPrimitiveFermiChart Gamma c).symm x), hmem⟩ =
      clampedComplexHarmonic R p q x := by
  intro hmem
  let := cyclic_discreteTopology (classDeck Gamma c) (classDeck_hyperbolic Gamma c)
  have hl := original_class_deck_length Gamma c
  unfold actualPrimitiveEmbeddedHarmonic
  have hh := actualEmbeddedHarmonicTrial_frame Gamma
    (primitiveLoop Gamma (Classes.representative Gamma c)) (original_class_loop_simple Gamma c hs)
    (primitiveLift Gamma (Classes.representative Gamma c)) (fun _ => rfl) (classDeck Gamma c)
    (primitiveLift_endpoints Gamma _) (classDeck_hyperbolic Gamma c) R p q x
    (by simpa only [hl] using hx)
  have he : (actualPrimitiveFermiChart Gamma c).symm x =
      conjugator (classDeck Gamma c) (classDeck_hyperbolic Gamma c) •
        fermiPoint x.1 (translationLength (classDeck Gamma c) * x.2) := by
    apply (actualPrimitiveFermiChart Gamma c).injective
    exact ((actualPrimitiveFermiChart Gamma c).apply_symm_apply x).trans
      (axialFermiChart_frame (classDeck Gamma c) (classDeck_hyperbolic Gamma c) x).symm
  dsimp only
  simp only [he]
  exact hh

end WP.V5.Stage1.FermiCollar
