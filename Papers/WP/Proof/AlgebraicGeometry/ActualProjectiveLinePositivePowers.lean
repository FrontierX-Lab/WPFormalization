import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting

/-! Positive-degree matching and exactness on the actual two charts of the projective line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite Polynomial LaurentPolynomial
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.ProjectiveH1

/-- The nonnegative-degree Laurent difference is surjective over any coefficient ring. -/
theorem exists_laurentNonnegativeDegreeDifference {R : Type*} [CommRing R]
    (d : ℕ) (z : LaurentPolynomial R) :
    ∃ p q : R[X], q.toLaurent - T (d : ℤ) * LaurentPolynomial.invert p.toLaurent = z := by
  obtain ⟨a, b, h⟩ := exists_laurent_difference z
  refine ⟨X ^ d * a, b, ?_⟩
  rw [map_mul, Polynomial.toLaurent_X_pow, map_mul, invert_T, ← mul_assoc, ← T_add,
    add_neg_cancel, T_zero, one_mul]
  exact h

variable (K : Type) [Field K]

private abbrev W := (lineOverlap K).opensRange
private abbrev O (i : Bool) := (linePolynomialChart K i).opensRange

private theorem hO (i : Bool) : W K ≤ O K i := by
  change (lineOverlap K).opensRange ≤ O K i
  rw [lineOverlap_range]
  cases i
  · exact inf_le_left
  · exact inf_le_right

private abbrev restriction (i : Bool) :=
  (projectiveLine K).presheaf.map (homOfLE (hO K i)).op
private abbrev overlapEval := (affineImageSectionsIso (lineOverlap K)).commRingCatIsoToRingEquiv
private abbrev chartEval (i : Bool) :=
  (affineImageSectionsIso (linePolynomialChart K i)).commRingCatIsoToRingEquiv

/-- The original transition coefficient of nonnegative degree on the literal Laurent overlap. -/
def linePositivePowerTransition (d : ℕ) : Γ(projectiveLine K, W K) :=
  (overlapEval K).symm (T (d : ℤ))

theorem linePositivePowerTransition_isUnit (d : ℕ) : IsUnit (linePositivePowerTransition K d) :=
  (isUnit_T (d : ℤ)).map (overlapEval K).symm.toRingHom

private theorem eval_restriction (i : Bool) (p : K[X]) :
    overlapEval K (restriction K i ((chartEval K i).symm p)) = lineLaurentPolynomial K i p := by
  have h := ConcreteCategory.congr_hom (lineOverlap_sections K i (hO K i))
    ((chartEval K i).symm p)
  change overlapEval K (restriction K i ((chartEval K i).symm p)) =
    lineLaurentPolynomial K i ((chartEval K i) ((chartEval K i).symm p)) at h
  simpa only [RingEquiv.apply_symm_apply] using h

private theorem evalPositive (a : K[X]) :
    lineLaurentPolynomial K true a = a.toLaurent := by
  rw [lineLaurent_positive]
  rfl

private theorem evalNegative (a : K[X]) :
    lineLaurentPolynomial K false a = LaurentPolynomial.invert a.toLaurent := by
  rw [lineLaurent_negative, RingHom.comp_apply, evalPositive]
  rfl

/-- The genuine two-chart positive-degree section difference is surjective
on the original projective line's actual Laurent intersection. -/
theorem linePositivePower_sectionDifference (d : ℕ) (z : Γ(projectiveLine K, W K)) :
    ∃ s₀ : Γ(projectiveLine K, O K false), ∃ s₁ : Γ(projectiveLine K, O K true),
      restriction K true s₁ - linePositivePowerTransition K d * restriction K false s₀ = z := by
  obtain ⟨p, q, h⟩ := exists_laurentNonnegativeDegreeDifference d (overlapEval K z)
  refine ⟨(chartEval K false).symm p, (chartEval K true).symm q, (overlapEval K).injective ?_⟩
  rw [map_sub, map_mul, eval_restriction, eval_restriction, evalPositive, evalNegative,
    linePositivePowerTransition, RingEquiv.apply_symm_apply]
  exact h

/-- The original coordinate on a chart of the projective line. -/
def linePositivePowerChartCoordinate (i : Bool) : Γ(projectiveLine K, O K i) :=
  (chartEval K i).symm X

/-- The chart-unit coefficient pairs have the literal opposing polynomial powers. -/
theorem linePositivePower_chartUnit_pairs (d : ℕ) :
    restriction K true (linePositivePowerChartCoordinate K true ^ d) =
      linePositivePowerTransition K d * restriction K false 1 ∧
    restriction K true 1 = linePositivePowerTransition K d *
      restriction K false (linePositivePowerChartCoordinate K false ^ d) := by
  unfold linePositivePowerChartCoordinate
  rw [← map_pow, ← map_pow]
  constructor
  · apply (overlapEval K).injective
    rw [map_mul, map_one, map_one, mul_one, eval_restriction, evalPositive,
      Polynomial.toLaurent_X_pow, linePositivePowerTransition, RingEquiv.apply_symm_apply]
  · apply (overlapEval K).injective
    rw [map_mul, map_one, map_one, eval_restriction, evalNegative,
      Polynomial.toLaurent_X_pow, invert_T, linePositivePowerTransition,
      RingEquiv.apply_symm_apply, ← T_add, add_neg_cancel, T_zero]

/-- The two actual chart-image pairs with a unit on their respective charts
match for every nonnegative degree. -/
theorem linePositivePower_unit_matching_pairs (d : ℕ) :
    (∃ s₁ : Γ(projectiveLine K, O K true),
      restriction K true s₁ = linePositivePowerTransition K d * restriction K false 1) ∧
    (∃ s₀ : Γ(projectiveLine K, O K false),
      restriction K true 1 = linePositivePowerTransition K d * restriction K false s₀) := by
  obtain ⟨h₀, h₁⟩ := linePositivePower_chartUnit_pairs K d
  exact ⟨⟨_, h₀⟩, ⟨_, h₁⟩⟩

end WP.AlgebraicGeometry.ProjectiveH1
