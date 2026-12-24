import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryPhysicalSpineLength
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftShapeKernel
import Mathlib.Probability.Moments.MGFAnalytic

/-! The moment of the original marked physical edge has vanishing
first-order logarithmic error after centering by its original mean. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private def physicalLengthReal (d : BlackMutantRootSeed) : ℝ :=
  actualBlackMutantPhysicalEdgeLength d

private theorem measurable_physicalLengthReal : Measurable physicalLengthReal :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    measurable_actualBlackMutantPhysicalEdgeLength

/-- The mean of the genuine physical distance of the original
size-biased continuing black child. -/
def actualBlackMutantPhysicalLengthMean : ℝ := ∫ d, physicalLengthReal d ∂blackMutantRootMeasure

private theorem physicalLengthReal_exp_mem_interior :
    0 ∈ interior (integrableExpSet physicalLengthReal blackMutantRootMeasure) := by
  obtain ⟨δ,hδ,hFinite⟩ := actualBlackMutantPhysicalEdgeLength_exponential_moment
  have hMeas (v : ℝ) : Measurable (fun d => Real.exp (v * physicalLengthReal d)) :=
    (measurable_const.mul measurable_physicalLengthReal).exp
  have hInt : Integrable (fun d => Real.exp (δ * physicalLengthReal d)) blackMutantRootMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable (hMeas δ).aestronglyMeasurable
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mp hFinite
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (Iio_mem_nhds hδ) ?_
  intro v hv
  apply hInt.mono_nonneg (hMeas v).aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  exact Eventually.of_forall fun d => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mem_Iio.mp hv).le (Nat.cast_nonneg _))

private theorem physicalLengthReal_cgf_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ v : ℝ in 𝓝 0,
      cgf physicalLengthReal blackMutantRootMeasure v - v * actualBlackMutantPhysicalLengthMean
        ≤ ε * |v| := by
  let μ := blackMutantRootMeasure
  let : IsProbabilityMeasure μ := original_blackMutantRootMeasure_probability
  have hDer : HasDerivAt (mgf physicalLengthReal μ) actualBlackMutantPhysicalLengthMean 0 := by
    simpa [actualBlackMutantPhysicalLengthMean] using
      hasDerivAt_mgf physicalLengthReal_exp_mem_interior
  have hLog : HasDerivAt (cgf physicalLengthReal μ) actualBlackMutantPhysicalLengthMean 0 := by
    change HasDerivAt (fun v => Real.log (mgf physicalLengthReal μ v)) _ _
    simpa only [mgf_zero,div_one] using (hDer.log (by rw [mgf_zero]; exact one_ne_zero))
  have h := hLog.isLittleO.bound hε
  filter_upwards [h] with v hv
  have hb : |cgf physicalLengthReal μ v - v * actualBlackMutantPhysicalLengthMean| ≤ ε * |v| := by
    simpa only [cgf_zero,sub_zero,smul_eq_mul,Real.norm_eq_abs] using hv
  exact (le_abs_self _).trans hb

/-- Arbitrarily small exponential rates are available on both signs
after centering by the genuine marked edge mean. -/
theorem actualBlackMutantPhysicalLength_centered_exponential_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ v : ℝ in 𝓝 0,
      (∫⁻ d, ENNReal.ofReal (Real.exp (v * ((actualBlackMutantPhysicalEdgeLength d : ℝ) -
        actualBlackMutantPhysicalLengthMean))) ∂blackMutantRootMeasure) ≤
        ENNReal.ofReal (Real.exp (ε * |v|)) := by
  let μ := blackMutantRootMeasure
  let c := actualBlackMutantPhysicalLengthMean
  let : IsProbabilityMeasure μ := original_blackMutantRootMeasure_probability
  filter_upwards [physicalLengthReal_cgf_small ε hε,
    isOpen_interior.eventually_mem physicalLengthReal_exp_mem_interior] with v hv hInt
  have hV : Integrable (fun d => Real.exp (v * physicalLengthReal d)) μ :=
    interior_subset (s := integrableExpSet physicalLengthReal μ) hInt
  have hL : (∫⁻ d, ENNReal.ofReal (Real.exp (v * physicalLengthReal d)) ∂μ) =
      ENNReal.ofReal (mgf physicalLengthReal μ v) := by
    have hPos : 0 ≤ᵐ[μ] (fun d => Real.exp (v * physicalLengthReal d)) :=
      Eventually.of_forall fun _ => (Real.exp_pos _).le
    have hFin := (lintegral_ofReal_ne_top_iff_integrable hV.aestronglyMeasurable hPos).mpr hV
    rw [mgf,integral_eq_lintegral_of_nonneg_ae hPos hV.aestronglyMeasurable,
      ENNReal.ofReal_toReal hFin]
  have hSplit (d : BlackMutantRootSeed) :
      ENNReal.ofReal (Real.exp (v * (physicalLengthReal d - c))) =
        ENNReal.ofReal (Real.exp (-(v * c))) *
          ENNReal.ofReal (Real.exp (v * physicalLengthReal d)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  change (∫⁻ d, ENNReal.ofReal (Real.exp (v * (physicalLengthReal d - c))) ∂μ) ≤ _
  simp_rw [hSplit]
  have hMeas : Measurable (fun d => ENNReal.ofReal (Real.exp (v * physicalLengthReal d))) :=
    (measurable_const.mul measurable_physicalLengthReal).exp.ennreal_ofReal
  rw [lintegral_const_mul _ hMeas,hL,← ENNReal.ofReal_mul (Real.exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have hMGF : Real.exp (cgf physicalLengthReal μ v) = mgf physicalLengthReal μ v :=
    Real.exp_log (mgf_pos hV)
  rw [← hMGF,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

end WP.V5.Brownian.BC.OrdinaryOffspring
