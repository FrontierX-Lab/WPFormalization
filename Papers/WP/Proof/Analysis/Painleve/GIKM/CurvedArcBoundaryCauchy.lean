import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyRemainderL2
import Papers.WP.Proof.Analysis.Painleve.GIKM.HalfRayBoundaryCauchy

/-! Same-arc Cauchy boundary operators in a regular original curve parameter. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Filter MeasureTheory Set
open scoped ENNReal

/-- A measurable parameterization with its actual derivative and explicit
chord and derivative bounds on the closed interval. -/
structure RegularCauchyArc (a b : ℝ) where
  parameter : ℝ → ℂ
  derivative : ℝ → ℂ
  chordConstant : ℝ
  derivativeConstant : ℝ
  chord_pos : 0 < chordConstant
  derivative_nonneg : 0 ≤ derivativeConstant
  measurable_parameter : Measurable parameter
  measurable_derivative : Measurable derivative
  hasDerivAt : ∀ t ∈ Icc a b, HasDerivAt parameter (derivative t) t
  derivative_lipschitz : ∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
    ‖derivative t - derivative s‖ ≤ derivativeConstant * |t - s|
  chord_lower : ∀ x ∈ Icc a b, ∀ s ∈ Icc a b,
    chordConstant * |s - x| ≤ ‖parameter s - parameter x‖

variable {a b : ℝ}

private abbrev arcMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Icc a b)

private def curvedArcRemainderIntegral (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) (x : ℝ) : ℂ :=
  ∫ s, curvedCauchyRemainder arc.parameter arc.derivative (x, s) * f s ∂arcMeasure a b

private lemma stronglyMeasurable_curvedArcRemainderIntegral (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) : StronglyMeasurable (curvedArcRemainderIntegral arc f) := by
  have hK : Measurable
      (fun p : ℝ × ℝ => curvedCauchyRemainder arc.parameter arc.derivative p * f p.2) := by
    have hγ := arc.measurable_parameter
    have hδ := arc.measurable_derivative
    have hf := (Lp.stronglyMeasurable f).measurable
    unfold curvedCauchyRemainder
    fun_prop
  exact hK.stronglyMeasurable.integral_prod_right'

private lemma eLpNorm_two_eq_root (μ : Measure ℝ) (f : ℝ → ℂ) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, show ∀ z : ℝ≥0∞, z ^ (2 : ℝ) = z ^ (2 : ℕ) from
    fun z => ENNReal.rpow_natCast z 2]

private lemma eLpNorm_curvedArcRemainderIntegral_le (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) :
    eLpNorm (curvedArcRemainderIntegral arc f) 2 (arcMeasure a b) ≤
      (ENNReal.ofReal (arc.derivativeConstant / arc.chordConstant) * volume (Icc a b)) *
        eLpNorm f 2 (arcMeasure a b) := by
  let μ := arcMeasure a b
  let A := ENNReal.ofReal (arc.derivativeConstant / arc.chordConstant) * volume (Icc a b)
  let g := curvedArcRemainderIntegral arc f
  have hg : AEStronglyMeasurable g μ :=
    (stronglyMeasurable_curvedArcRemainderIntegral arc f).aestronglyMeasurable
  have hSquare : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂μ) ≤ A ^ (2 : ℕ) * ∫⁻ s, ‖f s‖ₑ ^ (2 : ℕ) ∂μ :=
    (curved_cauchy_remainder_integrable_and_square arc.parameter arc.derivative a b
      arc.chordConstant arc.derivativeConstant arc.chord_pos arc.derivative_nonneg
      arc.measurable_parameter arc.measurable_derivative arc.hasDerivAt arc.derivative_lipschitz
      arc.chord_lower (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).2
  have hPower := ENNReal.rpow_le_rpow hSquare (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hRoot : (A ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = A := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hRoot] at hPower
  exact (eLpNorm_two_eq_root μ g hg).le.trans
    (hPower.trans (by rw [eLpNorm_two_eq_root μ f (Lp.aestronglyMeasurable f)]))

private lemma curvedArcRemainderIntegral_memLp (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) :
    MemLp (curvedArcRemainderIntegral arc f) 2 (arcMeasure a b) :=
  (eLpNorm_curvedArcRemainderIntegral_le arc f).trans_lt
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top)
      (Lp.eLpNorm_lt_top f))

/-- The normalized nonsingular contribution to both same-arc traces. -/
def curvedArcRemainderL2 (arc : RegularCauchyArc a b) (f : RestrictedLineL2 (Icc a b)) :
    RestrictedLineL2 (Icc a b) :=
  cauchyFactor⁻¹ • (curvedArcRemainderIntegral_memLp arc f).toLp (curvedArcRemainderIntegral arc f)

theorem norm_curvedArcRemainderL2_le (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) :
    ‖curvedArcRemainderL2 arc f‖ ≤
      (‖cauchyFactor‖⁻¹ * (arc.derivativeConstant / arc.chordConstant) *
        (volume (Icc a b)).toReal) * ‖f‖ := by
  rw [curvedArcRemainderL2, norm_smul, norm_inv, Lp.norm_toLp, Lp.norm_def f]
  have hTop : (ENNReal.ofReal (arc.derivativeConstant / arc.chordConstant) *
      volume (Icc a b)) * eLpNorm f 2 (arcMeasure a b) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Icc_lt_top.ne)
      (Lp.eLpNorm_ne_top f)
  have hLe := ENNReal.toReal_mono hTop (eLpNorm_curvedArcRemainderIntegral_le arc f)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg arc.derivative_nonneg arc.chord_pos.le)] at hLe
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hLe (inv_nonneg.mpr (norm_nonneg _))

/-- Upper boundary operator for one actual oriented curved segment. -/
def upperCurvedArcCauchyProjection (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) : RestrictedLineL2 (Icc a b) :=
  upperRestrictedLineCauchyProjection measurableSet_Icc f + curvedArcRemainderL2 arc f

/-- Lower boundary operator for one actual oriented curved segment. -/
def lowerCurvedArcCauchyProjection (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) : RestrictedLineL2 (Icc a b) :=
  lowerRestrictedLineCauchyProjection measurableSet_Icc f + curvedArcRemainderL2 arc f

/-- The actual diagonal Cauchy remainder cancels in the boundary jump. -/
theorem upper_sub_lowerCurvedArcCauchyProjection (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) :
    upperCurvedArcCauchyProjection arc f - lowerCurvedArcCauchyProjection arc f = f := by
  rw [upperCurvedArcCauchyProjection, lowerCurvedArcCauchyProjection, add_sub_add_right_eq_sub,
    upper_sub_lowerRestrictedLineCauchyProjection]

/-- The original curved lower projection has the straight-line norm plus
the explicit nonsingular error on the actual parameter interval. -/
theorem norm_lowerCurvedArcCauchyProjection_le (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) :
    ‖lowerCurvedArcCauchyProjection arc f‖ ≤
      (1 + ‖cauchyFactor‖⁻¹ * (arc.derivativeConstant / arc.chordConstant) *
        (volume (Icc a b)).toReal) * ‖f‖ := by
  rw [lowerCurvedArcCauchyProjection, add_mul, one_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_lowerRestrictedLineCauchyProjection_le measurableSet_Icc f)
      (norm_curvedArcRemainderL2_le arc f))

/-- The normalized L² correction has the literal diagonal remainder integral. -/
theorem curvedArcRemainderL2_ae (arc : RegularCauchyArc a b)
    (f : RestrictedLineL2 (Icc a b)) :
    (curvedArcRemainderL2 arc f : ℝ → ℂ) =ᵐ[arcMeasure a b]
      fun x : ℝ => cauchyFactor⁻¹ * ∫ s : ℝ in Icc a b,
        curvedCauchyRemainder arc.parameter arc.derivative (x, s) * f s := by
  let D := (curvedArcRemainderIntegral_memLp arc f).toLp (curvedArcRemainderIntegral arc f)
  filter_upwards [Lp.coeFn_smul cauchyFactor⁻¹ D,
    (curvedArcRemainderIntegral_memLp arc f).coeFn_toLp] with x h₁ h₂
  rw [show curvedArcRemainderL2 arc f x = (cauchyFactor⁻¹ • D) x from rfl,
    h₁, Pi.smul_apply, smul_eq_mul,
    show D x = curvedArcRemainderIntegral arc f x from h₂]
  rfl

end WP.Analysis.PainleveCauchyActual
