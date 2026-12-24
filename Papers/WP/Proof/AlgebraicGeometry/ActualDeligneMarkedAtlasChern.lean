import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMarkedAtlasTransition

/-! The log class gains the new cotangent class wherever forgetting preserves stability. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.Geometry.IntrinsicConormalMatching.Coherence WP.Geometry.Cohomology
open scoped ContDiff

namespace Fresh

variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : OpenSmoothChartArrows I A E}
    {g n : ℕ} {R : I → Type} [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    [∀ i, Algebra ℂ (R i)]
    (P : ∀ i, ComplexPointChart (Spec.algebraMap ℂ (R i)) (C.chart i))
    (F : ∀ i, StableMarkedCurveFamily (Spec (CommRingCat.of (R i))) g (n + 1))
    (h : ∀ i, HasFiniteGeometricAutomorphisms (actualPrestableSelectedMarks Fin.castSuccEmb (F i)))
    (r : ∀ i, unit (Spec (CommRingCat.of (R i))) ≅ markedCotangent (F i) (Fin.last n))
    (x : ∀ i, TripleFrame (F i)) (y : ∀ i, TripleFrame (old (F i) (h i)))
    (L M N : OpenComplexLineFrames C)

local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of ℂ)

variable (hr : 2 < 2 * g + n) (H : Presents P F h r x y L M N)

def comparisonIso : OpenComplexLineFrameIso L (M.tensor N) where
  scalar i := complexRegularValue (P i).point (comparisonSection (h i) (r i) hr (x i) (y i)).val
  smooth i := (P i).regular _
  nonzero i _ hi := (P i).unit_ne_zero (comparisonSection (h i) (r i) hr (x i) (y i)) hi
  compatible a u hu := by
    rw [complexRegularValue_on _ _ (C.overlapSub a hu), complexRegularValue_on _ _ (C.mapsTo a hu)]
    obtain ⟨e, he, hv, hw⟩ := H a u hu
    dsimp only [OpenComplexLineFrames.tensor]
    rw [he, hv, hw]
    exact complexComparison (h _) (h _) _ _ e (r _) (r _) hr (x _) (y _) (x _) (y _)

include H hr in
theorem logarithmic_class_add
    (D : OpenComplexLineConnection C L)
    (D₀ : OpenComplexLineConnection C M)
    (D₁ : OpenComplexLineConnection C N) :
    D.firstChernQuotient = D₀.firstChernQuotient + D₁.firstChernQuotient :=
  ((comparisonIso P F h r x y L M N hr H).firstChernQuotient_eq D (D₀.tensor D₁)).trans
    (D₀.firstChernQuotient_tensor D₁)

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
