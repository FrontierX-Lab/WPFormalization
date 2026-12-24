import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedMarkedAtlas

/-! Construct the retained determinant connection and compare quotient classes. -/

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

variable (hr : 2 < 2 * g + n) (H : PresentsPair P F r x L N)

include H hr in
theorem exists_retainedConnection
    (D : OpenComplexLineConnection C L) (D₁ : OpenComplexLineConnection C N) :
    ∃ (M : OpenComplexLineFrames C) (D₀ : OpenComplexLineConnection C M),
      Presents P F h r x y L M N ∧
      D.firstChernQuotient = D₀.firstChernQuotient + D₁.firstChernQuotient := by
  obtain ⟨M,hM⟩ := retainedAtlas P F h r x y L N hr H
  let J := comparisonIso P F h r x y L M N hr hM
  let D₀ := untensor (J.transport D) D₁
  exact ⟨M,D₀,hM,logarithmic_class_add P F h r x y L M N hr hM D D₀ D₁⟩

end Fresh

end WP.AlgebraicGeometry.MarkedCurves.Deligne
