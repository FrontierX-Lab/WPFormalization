import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentBoundary
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevStraightMixedCorrection

/-! Actual jumps of the contour including the overlap of the positive segment and upper saddle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory Set
open scoped NNReal

private abbrev SaddleL2 := Lp ℂ 2 (volume : Measure ℝ)

private def splitSaddleResidualRepresentative {a : ℝ} (ha : 1 ≤ a)
    (σ : ℂ) (i j : Fin 2) : ℝ → ℂ :=
  (Iio 0).piecewise (kapaevVariableSaddleResidualDensity ha (σ - I) i j)
    (kapaevVariableSaddleResidualDensity ha σ i j)

private lemma splitSaddleResidualRepresentative_memLp {a : ℝ} (ha : 1 ≤ a)
    (σ : ℂ) (i j : Fin 2) : MemLp (splitSaddleResidualRepresentative ha σ i j) 2 volume :=
  MemLp.piecewise measurableSet_Iio ((Lp.memLp _).mono_measure Measure.restrict_le_self)
    ((Lp.memLp _).mono_measure Measure.restrict_le_self)

/-- Use the multiplier after composition with the positive Stokes factor on the upper saddle. -/
def kapaevSplitSaddleResidualDensity {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) : SaddleL2 :=
  (splitSaddleResidualRepresentative_memLp ha σ i j).toLp _

theorem kapaevSplitSaddleResidualDensity_ae {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) :
    (kapaevSplitSaddleResidualDensity ha σ i j : ℝ → ℂ) =ᵐ[volume]
      fun q => kapaevVariableSaddleResidualEntry a (if q < 0 then σ - I else σ) i j q := by
  have hUV := (splitSaddleResidualRepresentative_memLp ha σ i j).coeFn_toLp
  filter_upwards [hUV, kapaevVariableSaddleResidualDensity_ae ha (σ - I) i j,
    kapaevVariableSaddleResidualDensity_ae ha σ i j] with q hq hu hv
  change kapaevSplitSaddleResidualDensity ha σ i j q = _ at hq
  rw [hq, splitSaddleResidualRepresentative]
  by_cases hQ : q < 0
  · simpa only [Set.piecewise, mem_Iio, if_pos hQ] using hu
  · simpa only [Set.piecewise, mem_Iio, if_neg hQ] using hv

theorem norm_kapaevSplitSaddleResidualDensity_le {a : ℝ} (ha : 1 ≤ a) (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ), ‖kapaevSplitSaddleResidualDensity ha σ i j q‖ ≤
      (9 * (‖σ‖ + ‖σ - I‖)) / a := by
  have hUV := (splitSaddleResidualRepresentative_memLp ha σ i j).coeFn_toLp
  filter_upwards [hUV, norm_kapaevVariableSaddleResidualDensity_le ha (σ - I) i j,
    norm_kapaevVariableSaddleResidualDensity_le ha σ i j] with q hq hu hv
  change kapaevSplitSaddleResidualDensity ha σ i j q = _ at hq
  rw [hq, splitSaddleResidualRepresentative]
  have hA : 0 < a := zero_lt_one.trans_le ha
  by_cases hQ : q < 0
  · simp only [Set.piecewise, mem_Iio, if_pos hQ]
    exact hu.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (by norm_num)) hA.le)
  · simp only [Set.piecewise, mem_Iio, if_neg hQ]
    exact hv.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (by norm_num)) hA.le)

/-- The exact physical residual densities on the complete original contour. -/
def kapaevFiveComponentResidualDensity {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) : KapaevFiveComponentDensity ρ :=
  (((kapaevStraightMixedResidualDensity h σ i j).1,
    kapaevSplitSaddleResidualDensity h.large σ i j), kapaevPositiveAiryTailResidualDensity h i j)

theorem kapaevFiveComponentResidualDensity_saddle_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ q ∂(volume : Measure ℝ),
      (kapaevFiveComponentPhysicalDensity h (kapaevFiveComponentResidualDensity h σ i j)).1.2 q =
        ((if q < 0 then σ - I else σ) / 2 * kapaevVariableSaddleMatrix a q i j) *
          saddleJumpExponential a q := by
  filter_upwards [kapaevMixedPhysicalDensity_saddle_ae h
    (kapaevFiveComponentResidualDensity h σ i j).1,
    kapaevSplitSaddleResidualDensity_ae h.large σ i j] with q hq hr
  change (kapaevMixedPhysicalDensity h (kapaevFiveComponentResidualDensity h σ i j).1).2 q = _
  rw [hq]
  change kapaevSplitSaddleResidualDensity h.large σ i j q * kapaevSaddleHalfPhase a q = _
  rw [hr, kapaevVariableSaddleResidualEntry, mul_assoc, ← pow_two, kapaevSaddleHalfPhase_sq]

theorem kapaevFiveComponentResidualDensity_positive_ae {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ : ℂ) (i j : Fin 2) :
    ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
      (kapaevFiveComponentPhysicalDensity h (kapaevFiveComponentResidualDensity h σ i j)).2 s =
        (I / 2 * kapaevShiftedUpperMatrix ((a * (ρ + s) : ℝ) : ℂ) i j) *
          exp (2 * kapaevG a (kapaevPositiveAiryTailPoint a ρ s)) := by
  filter_upwards [kapaevPositiveTailPhysicalDensity_ae h (kapaevPositiveAiryTailResidualDensity h i j),
    kapaevPositiveAiryTailResidualDensity_ae h i j] with s hs hj
  change kapaevPositiveTailPhysicalDensity h (kapaevPositiveAiryTailResidualDensity h i j) s = _
  rw [hs, hj, kapaevPositiveAiryTailResidualEntry, mul_assoc, kapaevPositiveAiryTailHalfPhase,
    ← Complex.exp_add, two_mul]

end WP.Analysis.PainleveKapaevSaddleActual
