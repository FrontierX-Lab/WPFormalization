import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryRightSiblingStep
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.OffspringExponentialMoment
import Mathlib.Probability.Moments.MGFAnalytic

/-! The actual right-sibling step is a probability law with finite
exponential moments. Its true mean centers the original spine step. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- For each original arity, retain every actual right-sibling count
with its original root-patch weight. -/
def actualOrdinaryRightSiblingStepLaw : Measure ℕ :=
  Measure.sum (fun k : ℕ => rawOffspringWeight k •
    Measure.sum (fun i : Fin k => Measure.dirac i.val))

/-- The actual step-law expectation agrees with the weighted angular
patch and marked-port sum. -/
theorem actualOrdinaryRightSiblingStepLaw_lintegral (f : ℕ → ℝ≥0∞) :
    (∫⁻ k, f k ∂actualOrdinaryRightSiblingStepLaw) = actualOrdinaryRightSiblingOneStepMass f := by
  unfold actualOrdinaryRightSiblingStepLaw
  rw [actualOrdinaryRightSiblingOneStepMass_eq_arity, lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_sum_measure, tsum_fintype]
  simp

/-- Criticality normalizes the actual right-sibling law to mass one. -/
instance actualOrdinaryRightSiblingStepLaw_probability :
    IsProbabilityMeasure actualOrdinaryRightSiblingStepLaw where
  measure_univ := by
    simpa using (actualOrdinaryRightSiblingStepLaw_lintegral (fun _ => 1)).trans
      actualOrdinaryRightSiblingOneStepMass_one

private theorem arity_times_exp_half_le (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    (k : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((δ / 2) * (k : ℝ))) ≤
      ENNReal.ofReal (2 / δ) * ENNReal.ofReal (Real.exp (δ * (k : ℝ))) := by
  rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 / δ)]
  apply ENNReal.ofReal_le_ofReal
  let c := (δ / 2) * (k : ℝ)
  have hc : c ≤ Real.exp c :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp c)
  have hScale : (k : ℝ) = (2 / δ) * c := by dsimp [c]; field_simp
  have hExp : Real.exp (δ * (k : ℝ)) = Real.exp c * Real.exp c := by
    rw [← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  change (k : ℝ) * Real.exp c ≤ 2 / δ * Real.exp (δ * (k : ℝ))
  rw [hExp, hScale, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    (by positivity)

/-- The actual right-sibling law has a strictly positive exponential
moment parameter inherited from the original offspring weights. -/
theorem actualOrdinaryRightSiblingStepLaw_exponential_moment :
    ∃ δ : ℝ, 0 < δ ∧
      (∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (δ * (k : ℝ)))
        ∂actualOrdinaryRightSiblingStepLaw) ≠ ∞ := by
  obtain ⟨δ, hδ, hWeights⟩ := original_offspring_exponential_moment
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  let F (k : ℕ) := ENNReal.ofReal (Real.exp ((δ / 2) * (k : ℝ)))
  change (∫⁻ k, F k ∂actualOrdinaryRightSiblingStepLaw) ≠ ∞
  rw [actualOrdinaryRightSiblingStepLaw_lintegral, actualOrdinaryRightSiblingOneStepMass_eq_arity]
  have hFinite : ENNReal.ofReal (2 / δ) *
      (∑' k : ℕ, ENNReal.ofReal (Real.exp (δ * (k : ℝ))) * rawOffspringWeight k) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWeights
  refine ne_top_of_le_ne_top hFinite ?_
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  let G := ENNReal.ofReal (Real.exp (δ * (k : ℝ)))
  have hSum : (∑ i : Fin k, F i.val) ≤ (k : ℝ≥0∞) * F k := by
    calc
      _ ≤ ∑ _ : Fin k, F k := by
        apply Finset.sum_le_sum
        intro i _
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr i.isLt.le) (half_pos hδ).le))
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ rawOffspringWeight k * ((k : ℝ≥0∞) * F k) := mul_le_mul_of_nonneg_left hSum bot_le
    _ ≤ rawOffspringWeight k * (ENNReal.ofReal (2 / δ) * G) :=
      mul_le_mul_of_nonneg_left (arity_times_exp_half_le δ hδ k) bot_le
    _ = _ := by dsimp [G]; ac_rfl

private def rightSiblingCountReal (k : ℕ) : ℝ := k

private theorem measurable_rightSiblingCountReal : Measurable rightSiblingCountReal :=
  measurable_of_countable _

/-- The mean number of right siblings of an original angular marked step. -/
def actualOrdinaryRightSiblingMean : ℝ :=
  ∫ k, rightSiblingCountReal k ∂actualOrdinaryRightSiblingStepLaw

private theorem rightSiblingCountReal_exp_mem_interior :
    0 ∈ interior (integrableExpSet rightSiblingCountReal actualOrdinaryRightSiblingStepLaw) := by
  obtain ⟨δ,hδ,hFinite⟩ := actualOrdinaryRightSiblingStepLaw_exponential_moment
  have hMeas (v : ℝ) : Measurable (fun d => Real.exp (v * rightSiblingCountReal d)) :=
    (measurable_const.mul measurable_rightSiblingCountReal).exp
  have hInt : Integrable (fun d => Real.exp (δ * rightSiblingCountReal d))
      actualOrdinaryRightSiblingStepLaw :=
    (lintegral_ofReal_ne_top_iff_integrable (hMeas δ).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp hFinite
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (Iio_mem_nhds hδ) ?_
  intro v hv
  apply hInt.mono_nonneg (hMeas v).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  exact Eventually.of_forall fun d => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mem_Iio.mp hv).le (Nat.cast_nonneg _))

private theorem rightSiblingCountReal_cgf_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ v : ℝ in 𝓝 0,
      cgf rightSiblingCountReal actualOrdinaryRightSiblingStepLaw v -
        v * actualOrdinaryRightSiblingMean
        ≤ ε * |v| := by
  let μ := actualOrdinaryRightSiblingStepLaw
  let : IsProbabilityMeasure μ := actualOrdinaryRightSiblingStepLaw_probability
  have hDer : HasDerivAt (mgf rightSiblingCountReal μ) actualOrdinaryRightSiblingMean 0 := by
    simpa [actualOrdinaryRightSiblingMean] using
      hasDerivAt_mgf rightSiblingCountReal_exp_mem_interior
  have hLog : HasDerivAt (cgf rightSiblingCountReal μ) actualOrdinaryRightSiblingMean 0 := by
    change HasDerivAt (fun v => Real.log (mgf rightSiblingCountReal μ v)) _ _
    simpa only [mgf_zero,div_one] using (hDer.log (by rw [mgf_zero]; exact one_ne_zero))
  have h := hLog.isLittleO.bound hε
  filter_upwards [h] with v hv
  have hb : |cgf rightSiblingCountReal μ v - v * actualOrdinaryRightSiblingMean| ≤ ε * |v| := by
    simpa only [cgf_zero,sub_zero,smul_eq_mul,Real.norm_eq_abs] using hv
  exact (le_abs_self _).trans hb

/-- Arbitrarily small exponential rates are available on both signs
after centering by the genuine marked right-sibling mean. -/
theorem actualOrdinaryRightSiblingStepLaw_centered_exponential_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ v : ℝ in 𝓝 0,
      (∫⁻ d, ENNReal.ofReal (Real.exp (v * ((d : ℝ) -
        actualOrdinaryRightSiblingMean))) ∂actualOrdinaryRightSiblingStepLaw) ≤
        ENNReal.ofReal (Real.exp (ε * |v|)) := by
  let μ := actualOrdinaryRightSiblingStepLaw
  let c := actualOrdinaryRightSiblingMean
  let : IsProbabilityMeasure μ := actualOrdinaryRightSiblingStepLaw_probability
  filter_upwards [rightSiblingCountReal_cgf_small ε hε,
    isOpen_interior.eventually_mem rightSiblingCountReal_exp_mem_interior] with v hv hInt
  have hV : Integrable (fun d => Real.exp (v * rightSiblingCountReal d)) μ :=
    interior_subset (s := integrableExpSet rightSiblingCountReal μ) hInt
  have hL : (∫⁻ d, ENNReal.ofReal (Real.exp (v * rightSiblingCountReal d)) ∂μ) =
      ENNReal.ofReal (mgf rightSiblingCountReal μ v) := by
    have hPos : 0 ≤ᵐ[μ] (fun d => Real.exp (v * rightSiblingCountReal d)) :=
      Eventually.of_forall fun _ => (Real.exp_pos _).le
    have hFin := (lintegral_ofReal_ne_top_iff_integrable hV.aestronglyMeasurable hPos).mpr hV
    rw [mgf,integral_eq_lintegral_of_nonneg_ae hPos hV.aestronglyMeasurable,
      ENNReal.ofReal_toReal hFin]
  have hSplit (d : ℕ) :
      ENNReal.ofReal (Real.exp (v * (rightSiblingCountReal d - c))) =
        ENNReal.ofReal (Real.exp (-(v * c))) *
          ENNReal.ofReal (Real.exp (v * rightSiblingCountReal d)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  change (∫⁻ d, ENNReal.ofReal (Real.exp (v * (rightSiblingCountReal d - c))) ∂μ) ≤ _
  simp_rw [hSplit]
  have hMeas : Measurable (fun d => ENNReal.ofReal (Real.exp (v * rightSiblingCountReal d))) :=
    (measurable_const.mul measurable_rightSiblingCountReal).exp.ennreal_ofReal
  rw [lintegral_const_mul _ hMeas,hL,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hMGF : Real.exp (cgf rightSiblingCountReal μ v) = mgf rightSiblingCountReal μ v :=
    Real.exp_log (mgf_pos hV)
  rw [← hMGF,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end WP.V5.Brownian.BC.OrdinaryOffspring
