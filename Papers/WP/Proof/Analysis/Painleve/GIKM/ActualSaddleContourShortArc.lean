import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualSaddleContourRegularArc

/-! Short regular segments of the literal saddle contour around each original parameter. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Set
open PainleveCauchyActual

/-- Every point of the original saddle contour admits a short original
parameter interval satisfying the bilateral normal-approach bounds. -/
theorem exists_saddleContour_short_regularCauchyArc {a : ℝ} (ha : 0 < a) (q : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ A : RegularCauchyArc (q - ρ) (q + ρ),
      A.parameter = saddleContour a ∧ A.derivative = saddleContourDeriv a ∧
      A.chordConstant = 6 * a ∧
      (∀ x ∈ Icc (q - ρ) (q + ρ), A.chordConstant ≤ ‖A.derivative x‖) ∧
      (∀ x ∈ Icc (q - ρ) (q + ρ), ∀ s ∈ Icc (q - ρ) (q + ρ),
        2 * A.derivativeConstant * |s - x| ≤ A.chordConstant) := by
  obtain ⟨A₀, hParam, hDeriv, hChord⟩ := exists_saddleContour_regularCauchyArc ha (q - 1) (q + 1)
  let ρ := min (1 : ℝ) (a / (A₀.derivativeConstant + 1))
  have hL := A₀.derivative_nonneg
  have hD : 0 < A₀.derivativeConstant + 1 := by positivity
  have hPos : 0 < ρ := lt_min (by norm_num) (div_pos ha hD)
  have h₁ : ρ ≤ 1 := min_le_left _ _
  have h₂ : ρ ≤ a / (A₀.derivativeConstant + 1) := min_le_right _ _
  have hSmall : A₀.derivativeConstant * ρ ≤ a := by
    have h := (le_div_iff₀ hD).mp h₂
    nlinarith only [h, hPos]
  have hSub : Icc (q - ρ) (q + ρ) ⊆ Icc (q - 1) (q + 1) :=
    Icc_subset_Icc (by linarith) (by linarith)
  let A : RegularCauchyArc (q - ρ) (q + ρ) :=
    { parameter := A₀.parameter
      derivative := A₀.derivative
      chordConstant := A₀.chordConstant
      derivativeConstant := A₀.derivativeConstant
      chord_pos := A₀.chord_pos
      derivative_nonneg := A₀.derivative_nonneg
      measurable_parameter := A₀.measurable_parameter
      measurable_derivative := A₀.measurable_derivative
      hasDerivAt := fun t ht => A₀.hasDerivAt t (hSub ht)
      derivative_lipschitz := fun t ht s hs => A₀.derivative_lipschitz t (hSub ht) s (hSub hs)
      chord_lower := fun x hx s hs => A₀.chord_lower x (hSub hx) s (hSub hs) }
  refine ⟨ρ, hPos, A, hParam, hDeriv, hChord, ?_, ?_⟩
  · intro x _
    change A₀.chordConstant ≤ ‖A₀.derivative x‖
    rw [hChord, hDeriv]
    exact saddleContourDeriv_norm_lower ha x
  · rintro x ⟨hx₁, hx₂⟩ s ⟨hs₁, hs₂⟩
    have hAbs : |s - x| ≤ 2 * ρ := abs_le.mpr ⟨by linarith, by linarith⟩
    change 2 * A₀.derivativeConstant * |s - x| ≤ A₀.chordConstant
    rw [hChord]
    refine (mul_le_mul_of_nonneg_left hAbs (by positivity)).trans ?_
    nlinarith only [hSmall, ha]

end WP.Analysis.PainleveKapaevSaddleActual
