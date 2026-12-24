import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTrinionThirdMarkGeneration
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTrinionIsoOfNormalizedSection
import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFiniteMarkEvaluationRatios

/-! A whole section with its normalized finite marked evaluation determines
the original affine marked trinion isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1 WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R]
    (F : PointedRationalStableFamily (Spec (CommRingCat.of R)) 3)
private abbrev A := actualGenusZeroTrinionStableMarkedFamily F
private abbrev σ := (A F).prestable.marks
private abbrev t₀ := actualSingleMarkDivisorSection (A F) 2
private abbrev M := actualSingleMarkDivisorLine (A F) 2
set_option maxHeartbeats 300000 in
-- The same literal normalized ratio is passed to the third-mark and whole-map criteria.
private theorem markedIso_of_ratioPair (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (t : unit (A F).prestable.curve ⟶ M F) (h : actualTrinionFiniteMarkRatioPair (A F) t = (0, 1)) :
    Nonempty (MarkedFamilyIso F.prestable.projection (toBase K R ρ) F.prestable.marks
      (originalRelativeMark K (basePoint K R ρ))) := by
  let : IsIso (actualMarkedLinePullSection (σ F 0) (t₀ F)) :=
    actualTrinionFiniteMarkFrame (A F) 0 (by decide)
  let : IsIso (actualMarkedLinePullSection (σ F 1) (t₀ F)) :=
    actualTrinionFiniteMarkFrame (A F) 1 (by decide)
  have h₀ : actualMarkedLineRatio (t₀ F) (σ F 0) t = 0 := congrArg Prod.fst h
  have h₁ : actualMarkedLineRatio (t₀ F) (σ F 1) t = 1 := congrArg Prod.snd h
  let : IsIso (actualMarkedLinePullSection (σ F 2) t) :=
    actualTrinion_normalizedSection_generates_at_thirdMark F t h₀ h₁
  exact exists_actualTrinion_markedRelativeLineIso_of_normalizedSection F K ρ t h₀ h₁

private theorem ratioFromRange {Y : Scheme.{0}} {L : Y.Modules}
    (q : Y ⟶ Spec (CommRingCat.of R))
    (a b : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (s : unit Y ⟶ L) [IsIso (actualMarkedLinePullSection a s)]
    [IsIso (actualMarkedLinePullSection b s)]
    (P : ((affineGroundModuleSheafFunctor q).obj L).obj.obj (op ⊤) →ₗ[R] (R × R))
    (hP : ∀ x, P x = actualMarkedLineAffineEvaluationPair q a b ha hb s x)
    (h : (0, 1) ∈ LinearMap.range P) :
    ∃ t : unit Y ⟶ L, actualMarkedLineUnitRatioPair a b s t = (0, 1) := by
  obtain ⟨x, hx⟩ := LinearMap.mem_range.mp h
  exact ⟨(actualGlobalUnitSectionEquiv L).symm x,
    (actualMarkedLineAffineEvaluationPair_ratios q a b ha hb s x).symm.trans
      ((hP x).symm.trans hx)⟩

private theorem normalizedRatio
    (h : (0, 1) ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation (A F))) :
    ∃ t : unit (A F).prestable.curve ⟶ M F, actualTrinionFiniteMarkRatioPair (A F) t = (0, 1) :=
  @ratioFromRange R _ (A F).prestable.curve (M F) (A F).prestable.projection (σ F 0) (σ F 1)
    ((A F).prestable.section_eq 0) ((A F).prestable.section_eq 1) (t₀ F)
    (actualTrinionFiniteMarkFrame (A F) 0 (by decide))
    (actualTrinionFiniteMarkFrame (A F) 1 (by decide))
    (actualTrinionFiniteMarkEvaluation (A F)) (fun _ => rfl) h

/-- The original marked affine trinion is isomorphic to the relative
projective line when one actual whole section has finite marked values zero and one. -/
theorem exists_actualTrinion_markedRelativeLineIso_of_finiteMarkRange
    (K : Type) [Field K] (ρ : Polynomial K →+* R)
    (h : (0, 1) ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation (A F))) :
    Nonempty (MarkedFamilyIso F.prestable.projection (toBase K R ρ) F.prestable.marks
      (originalRelativeMark K (basePoint K R ρ))) := by
  exact (normalizedRatio F h).elim (markedIso_of_ratioPair F K ρ)

end WP.AlgebraicGeometry.MarkedCurves
