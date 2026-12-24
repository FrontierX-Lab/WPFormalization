import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionFiniteMarkEvaluationRatios

/-! A normalized original Cartier morphism gives a witness in the exact
linear marked evaluation range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "pull" => actualMarkedLinePullSection

variable {R : Type} [CommRing R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) 0 3)
private abbrev X := F.prestable.curve
private abbrev σ := F.prestable.marks
private abbrev M := actualSingleMarkDivisorLine F 2
private abbrev t₀ := actualSingleMarkDivisorSection F 2

set_option maxHeartbeats 40000 in
-- Only the two scalar coordinate equalities enter this pair comparison.
private theorem ratioPair_eq (t : unit (X F) ⟶ M F) [IsIso (pull (σ F 0) (t₀ F))]
    [IsIso (pull (σ F 1) (t₀ F))]
    (h₀ : actualMarkedLineRatio (t₀ F) (σ F 0) t = 0)
    (h₁ : actualMarkedLineRatio (t₀ F) (σ F 1) t = 1) :
    actualTrinionFiniteMarkRatioPair F t = (0, 1) :=
  Prod.ext h₀ h₁

private theorem pairRange_of_unitSection {Y : Scheme.{0}} {L : Y.Modules}
    (q : Y ⟶ Spec (CommRingCat.of R))
    (a b : Spec (CommRingCat.of R) ⟶ Y) (ha : a ≫ q = 𝟙 _) (hb : b ≫ q = 𝟙 _)
    (s : unit Y ⟶ L) [IsIso (pull a s)] [IsIso (pull b s)]
    (P : ((affineGroundModuleSheafFunctor q).obj L).obj.obj (Opposite.op ⊤) →ₗ[R] (R × R))
    (hP : ∀ x, P x = actualMarkedLineAffineEvaluationPair q a b ha hb s x)
    (t : unit Y ⟶ L) (ht : actualMarkedLineUnitRatioPair a b s t = (0, 1)) :
    (0, 1) ∈ LinearMap.range P := by
  refine LinearMap.mem_range.mpr ⟨actualGlobalUnitSectionEquiv L t, ?_⟩
  exact (actualMarkedLineAffineEvaluationPair_unitSection q a b ha hb s P hP t).trans ht

private theorem unitSection_range (t : unit (X F) ⟶ M F)
    (ht : actualTrinionFiniteMarkRatioPair F t = (0, 1)) :
    (0, 1) ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation F) :=
  @pairRange_of_unitSection R _ (X F) (M F) F.prestable.projection (σ F 0) (σ F 1)
    (F.prestable.section_eq 0) (F.prestable.section_eq 1) (t₀ F)
    (actualTrinionFiniteMarkFrame F 0 (by decide))
    (actualTrinionFiniteMarkFrame F 1 (by decide))
    (actualTrinionFiniteMarkEvaluation F) (fun _ => rfl) t ht

set_option maxHeartbeats 850000 in
-- Read the pair on the unique whole section of the true original morphism.
/-- An actual normalized Cartier morphism is a witness that the actual
linear pair evaluation has value zero and one. -/
theorem actualTrinionFiniteMarkEvaluation_normalized_lifts_of_unitSections
    (H : ∃ (t : unit (X F) ⟶ M F) (_ : IsIso (pull (σ F 0) (t₀ F)))
      (_ : IsIso (pull (σ F 1) (t₀ F))),
      actualMarkedLineRatio (t₀ F) (σ F 0) t = 0 ∧
      actualMarkedLineRatio (t₀ F) (σ F 1) t = 1 ∧ IsIso (pull (σ F 2) t)) :
    (0, 1) ∈ LinearMap.range (actualTrinionFiniteMarkEvaluation F) := by
  obtain ⟨t, i₀, i₁, h₀, h₁, _⟩ := H
  let _ := i₀
  let _ := i₁
  exact unitSection_range F t (ratioPair_eq F t h₀ h₁)

end WP.AlgebraicGeometry.MarkedCurves
