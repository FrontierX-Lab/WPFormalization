import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedSpanCotangentComparison

/-! Read marked cotangent transitions on a smooth presentation by complex
points of stable families and their Cartesian comparisons. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory
open WP.Geometry.Cohomology WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {I A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : OpenSmoothChartArrows I A E} {g n : ℕ}

/-- The algebraic data over the charts and arrows. No covering or
classification assertion about this system is built into this definition. -/
structure MarkedComplexCharts (C : OpenSmoothChartArrows I A E) (g n : ℕ) where
  B : I → Scheme.{0}
  base : ∀ i, B i ⟶ ground
  family : ∀ i, StableMarkedCurveFamily (B i) g n
  chart : ∀ i, ComplexPointChart (base i) (C.chart i)
  W : A → Scheme.{0}
  span : ∀ a, MarkedChartSpan (base (C.source a)) (base (C.target a))
    (family (C.source a)) (family (C.target a)) (W a)
  comparison : ∀ a, ComplexPointChart ((span a).left ≫ base (C.source a)) (C.overlap a)
  source : ∀ a x (hx : x ∈ C.overlap a),
    (comparison a).point ⟨x, hx⟩ ≫ (span a).left =
      (chart (C.source a)).point ⟨x, C.overlapSub a hx⟩
  target : ∀ a x (hx : x ∈ C.overlap a),
    (comparison a).point ⟨x, hx⟩ ≫ (span a).right =
      (chart (C.target a)).point ⟨C.arrow a x, C.mapsTo a hx⟩

namespace MarkedComplexCharts

variable (X : MarkedComplexCharts C g n) (j : Fin n)

abbrev Frames := ∀ i, unit (X.B i) ≅ markedCotangent (X.family i) j

variable (R : X.Frames j)

def transition (a : A) : Γ(X.W a, ⊤)ˣ :=
  markedCotangentTransition (X.span a).onCartesianFamilies j (R (C.source a)) (R (C.target a))

def line : OpenComplexLineFrames C where
  changeFrame a := complexRegularValue (X.comparison a).point (X.transition j R a)
  smooth a := (X.comparison a).regular _
  nonzero a _ hx := (X.comparison a).unit_ne_zero (X.transition j R a) hx

theorem changeFrame_eq (a : A) {x : E} (hx : x ∈ C.overlap a) :
    (X.line j R).changeFrame a x =
      complexPointEval ((X.comparison a).point ⟨x, hx⟩) (X.transition j R a) :=
  complexRegularValue_on _ _ hx

end MarkedComplexCharts

end WP.AlgebraicGeometry.MarkedCurves
