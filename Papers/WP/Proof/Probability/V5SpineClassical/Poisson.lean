import Papers.WP.Proof.Probability.V5SpineClassical.Poisson.StationaryL2
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Topology.MetricSpace.Contracting

/-! The stationary Doeblin minorization solves the centered Poisson equation
with the precise L² bound used by the original BC spine. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace WP.Probability.SpineClassical

open SpineClassicalProposal

private theorem exists_stationary_residual_kernel {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (K : Kernel E E) [IsMarkovKernel K]
    (hK : K.Invariant ν) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hMinor : ∀ x, ENNReal.ofReal ε • ν ≤ K x) :
    ∃ R : Kernel E E, IsMarkovKernel R ∧ R.Invariant ν ∧
      ∀ x, ((1 - ε).toNNReal : ℝ≥0∞) • R x + ENNReal.ofReal ε • ν = K x := by
  let c : ℝ≥0∞ := ((1 - ε).toNNReal : ℝ≥0∞)
  let a : ℝ≥0∞ := ENNReal.ofReal ε
  have hc : c ≠ 0 := by simp [c, hε₁]
  have hcTop : c ≠ ∞ := ENNReal.coe_ne_top
  have hSum : c + a = 1 := by
    change ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hε₁.le) hε.le]
    simp
  let _ : IsFiniteMeasure (a • ν) := ⟨by simp [a, Measure.smul_apply, smul_eq_mul]⟩
  let R : Kernel E E := ⟨fun x => c⁻¹ • (K x - a • ν), by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have hFun : (fun x => (c⁻¹ • (K x - a • ν)) s) =
        (fun x => c⁻¹ * (K x s - a * ν s)) := by
      funext x
      rw [Measure.smul_apply, Measure.sub_apply hs (hMinor x), Measure.smul_apply]
      rfl
    rw [hFun]
    exact ((Kernel.measurable_coe K hs).sub measurable_const).const_mul _⟩
  have row (x : E) : c • R x + a • ν = K x := by
    change c • (c⁻¹ • (K x - a • ν)) + a • ν = K x
    rw [smul_smul, ENNReal.mul_inv_cancel hc hcTop, one_smul, Measure.sub_add_cancel_of_le (hMinor x)]
  let hMarkov : IsMarkovKernel R := ⟨fun x => by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure E => m univ) (row x)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
    have hMul : c * R x univ = c * 1 := by
      simpa only [mul_one, hSum] using (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (h.trans hSum.symm)
    have hEq := congrArg (fun t : ℝ≥0∞ => c⁻¹ * t) hMul
    simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc hcTop, one_mul] using hEq⟩
  refine ⟨R, hMarkov, ?_, row⟩
  have hBind : c • (R ∘ₘ ν) + a • ν = K ∘ₘ ν := by
    ext s hs
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
      Measure.bind_apply hs (Kernel.aemeasurable R),
      Measure.bind_apply hs (Kernel.aemeasurable K)]
    change c * (∫⁻ x, R x s ∂ν) + a * ν s = _
    rw [← lintegral_const_mul _ (Kernel.measurable_coe R hs)]
    calc
      _ = ∫⁻ x, c * R x s + a * ν s ∂ν := by
        rw [lintegral_add_left ((Kernel.measurable_coe R hs).const_mul _),
          lintegral_const, measure_univ, mul_one]
      _ = _ := by
        apply lintegral_congr
        intro x
        simpa only [Measure.add_apply, Measure.smul_apply, smul_eq_mul] using
          congrArg (fun m : Measure E => m s) (row x)
  have hSumMeasure : c • ν + a • ν = ν := by rw [← add_smul, hSum, one_smul]
  have hScaled := (Measure.add_left_inj (a • ν) _ _).mp ((hBind.trans hK.def).trans hSumMeasure.symm)
  have h := congrArg (fun m : Measure E => c⁻¹ • m) hScaled
  change R ∘ₘ ν = ν
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc hcTop, one_smul] using h

/-- The original, registered Doeblin Poisson statement. The residual Markov
averaging operator contracts L², and Banach's theorem supplies the
solution with norm at most 1/ε times the original norm. -/
theorem classical_doeblin_poisson : DoeblinPoissonTarget := by
  intro E _ _ ν K _ _ hK ε hε hε₁ hMinor f _hfMeas hf hZero
  obtain ⟨R, hMarkov, hR, hRow⟩ := exists_stationary_residual_kernel ν K hK ε hε hε₁ hMinor
  let c : ℝ≥0 := (1 - ε).toNNReal
  have hc : (c : ℝ) = 1 - ε := by
    change (((1 - ε).toNNReal : ℝ≥0) : ℝ) = 1 - ε
    rw [Real.coe_toNNReal', max_eq_left (sub_nonneg.mpr hε₁.le)]
  let F : Lp ℝ 2 ν := hf.toLp f
  let U (g : Lp ℝ 2 ν) : Lp ℝ 2 ν := (c : ℝ) • stationaryKernelL2 hR g + F
  have hU : ContractingWith c U := by
    refine ⟨by exact_mod_cast (show (c : ℝ) < 1 by rw [hc]; linarith),
      LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    rw [show dist (U u) (U v) = ‖(c : ℝ) •
      (stationaryKernelL2 hR u - stationaryKernelL2 hR v)‖ by
        change dist ((c : ℝ) • stationaryKernelL2 hR u + F)
          ((c : ℝ) • stationaryKernelL2 hR v + F) = _
        rw [dist_add_right, dist_eq_norm, smul_sub]]
    rw [← stationaryKernelL2_sub, norm_smul, Real.norm_of_nonneg c.coe_nonneg, dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (stationaryKernelL2_norm_le hR (u-v)) c.coe_nonneg
  let g : Lp ℝ 2 ν := hU.fixedPoint
  have hFixed : U g = g := hU.fixedPoint_isFixedPt.eq
  have hSplit : ∀ᵐ x ∂ν, g x = (c : ℝ) * (∫ y, g y ∂R x) + f x := by
    filter_upwards [Lp.coeFn_add ((c : ℝ) • stationaryKernelL2 hR g) F,
      Lp.coeFn_smul (c : ℝ) (stationaryKernelL2 hR g),
      stationaryKernelL2_ae_eq hR g, MemLp.coeFn_toLp hf] with x hAdd hSmul hAverage hF
    change U g x = _ at hAdd
    rw [hFixed] at hAdd
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hSmul, hAverage, F, hF] using hAdd
  have hInt : Integrable g ν := (Lp.memLp g).integrable (by norm_num)
  have hIntR : Integrable g (R ∘ₘ ν) := by rw [hR]; exact hInt
  have hIntAvg : Integrable (fun x => ∫ y, g y ∂R x) ν := by
    rw [Measure.comp_eq_comp_const_apply] at hIntR
    simpa only [Kernel.const_apply] using hIntR.integral_comp
  have hInvInt : (∫ x, ∫ y, g y ∂R x ∂ν) = ∫ y, g y ∂ν := by
    calc
      _ = ∫ y, g y ∂(R ∘ₘ ν) := by
        rw [Measure.comp_eq_comp_const_apply] at hIntR ⊢
        simpa only [Kernel.const_apply] using (Kernel.integral_comp hIntR).symm
      _ = _ := by rw [hR]
  have hCentered : (∫ x, g x ∂ν) = 0 := by
    have hi := integral_congr_ae hSplit
    rw [integral_add (hIntAvg.const_mul _) (hf.integrable (by norm_num)),
      integral_const_mul, hInvInt, hZero, add_zero, hc] at hi
    have hProd : ε * (∫ x, g x ∂ν) = 0 := by nlinarith
    exact (mul_eq_zero.mp hProd).resolve_left hε.ne'
  have hEquation : ∀ᵐ x ∂ν, g x - (∫ y, g y ∂K x) = f x := by
    filter_upwards [hSplit, Measure.ae_integrable_of_integrable_comp hIntR] with x hx hRowInt
    rw [← hRow x,
      integral_add_measure (hRowInt.smul_measure ENNReal.coe_ne_top)
        (hInt.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, hCentered, smul_zero, add_zero,
      ENNReal.coe_toReal, smul_eq_mul, hx]
    ring
  refine ⟨g, (Lp.stronglyMeasurable g).measurable, Lp.memLp g, hCentered, hEquation, ?_⟩
  have hBound : ‖g‖ ≤ ‖F‖ / ε := by
    have hh := hU.dist_fixedPoint_le 0
    have hUZero : U 0 = F := by simp [U, stationaryKernelL2_zero hR]
    change dist (0 : Lp ℝ 2 ν) g ≤ dist 0 (U 0) / (1 - (c : ℝ)) at hh
    simpa only [hUZero, dist_zero_left, hc, sub_sub_cancel] using hh
  have hLeft : ENNReal.ofReal ‖g‖ = eLpNorm g 2 ν :=
    (ofReal_norm g).trans (Lp.enorm_def g)
  have hRight : ENNReal.ofReal ‖F‖ = eLpNorm f 2 ν :=
    (ofReal_norm F).trans (Lp.enorm_toLp hf)
  have hh := ENNReal.ofReal_le_ofReal hBound
  rwa [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le), ← one_div,
    hLeft, hRight] at hh

/-- A bounded harmonic readout of a stationary Doeblin kernel is constant.
For an invariant event the readout is its probability from the actual
initial state. -/
theorem stationary_doeblin_harmonic_constant {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (K : Kernel E E) [IsMarkovKernel K]
    (hK : K.Invariant ν) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε < 1)
    (hMinor : ∀ x, ENNReal.ofReal ε • ν ≤ K x)
    (f : E → ℝ) (hf : Measurable f) (hBound : ∀ x, |f x| ≤ 1)
    (hHarmonic : ∀ x, (∫ y, f y ∂K x) = f x) :
    ∀ x, f x = ∫ y, f y ∂ν := by
  obtain ⟨R, hMarkov, _, hRow⟩ := exists_stationary_residual_kernel ν K hK ε hε hε₁ hMinor
  let b := ∫ y, f y ∂ν
  let g (y : E) := f y - b
  have hInt (μ : Measure E) [IsProbabilityMeasure μ] : Integrable f μ :=
    (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable <|
      ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hBound x)
  have hReal : (((1 - ε).toNNReal : ℝ≥0) : ℝ) = 1 - ε := by
    rw [Real.coe_toNNReal', max_eq_left (sub_nonneg.mpr hε₁.le)]
  have hResidual (x : E) : g x = (1 - ε) * ∫ y, g y ∂R x := by
    have hValue := hHarmonic x
    rw [← hRow x, integral_add_measure ((hInt (R x)).smul_measure ENNReal.coe_ne_top)
      ((hInt ν).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.coe_toReal, hReal,
      ENNReal.toReal_ofReal hε.le, smul_eq_mul, smul_eq_mul] at hValue
    change f x - b = (1 - ε) * ∫ y, f y - b ∂R x
    rw [integral_sub (hInt (R x)) (integrable_const _), integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change f x - b = (1 - ε) * ((∫ y, f y ∂R x) - b)
    change (1 - ε) * (∫ y, f y ∂R x) + ε * b = f x at hValue
    nlinarith
  let A : Set ℝ := Set.range fun x => |g x|
  have hAbove : BddAbove A := by
    refine ⟨1 + |b|, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact (abs_sub (f x) b).trans (add_le_add_left (hBound x) _)
  let d := sSup A
  have hdd (x : E) : |g x| ≤ d := le_csSup hAbove ⟨x, rfl⟩
  intro x
  have hdNonneg : 0 ≤ d := (abs_nonneg _).trans (hdd x)
  have hd : d ≤ (1 - ε) * d := by
    refine csSup_le ⟨|g x|, ⟨x, rfl⟩⟩ ?_
    rintro _ ⟨y, rfl⟩
    have hNorm : |∫ z, g z ∂R y| ≤ d := by
      have h := norm_integral_le_of_norm_le_const (f := g) (C := d) (μ := R y)
        (ae_of_all (R y) (fun z => by simpa only [Real.norm_eq_abs] using hdd z))
      simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h
    change |g y| ≤ (1 - ε) * d
    rw [hResidual y, abs_mul, abs_of_nonneg (sub_nonneg.mpr hε₁.le)]
    exact mul_le_mul_of_nonneg_left hNorm (sub_nonneg.mpr hε₁.le)
  have hdz : d = 0 := by
    by_contra h
    have hdPos := lt_of_le_of_ne hdNonneg (Ne.symm h)
    nlinarith [mul_pos hε hdPos]
  have hAbs : |g x| = 0 := le_antisymm (hdz ▸ hdd x) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hAbs)

end WP.Probability.SpineClassical
