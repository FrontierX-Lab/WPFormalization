import Papers.WP.Proof.RandomGeometry.V5BCNative.RootTv.Density

/-! Own capped-density mass convergence on the SAME actual infinite complete
law. This is a common-mass deficit, not a redefinition of total variation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootTV
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution WP.V5.Brownian.BC.RootNormalizer

def capDensity (n : ℕ) (d : CompleteDecoration) : ℝ≥0∞ := min (rootLikelihood n d) 1

def capMass (n : ℕ) : ℝ≥0∞ := ∫⁻ d, capDensity n d ∂infiniteCompleteDecorationLaw

def commonMassDeficit (n : ℕ) : ℝ := 1-(capMass n).toReal

theorem measurable_capDensity (n : ℕ) : Measurable (capDensity n) :=
  (measurable_rootLikelihood n).min measurable_const

theorem capDensity_le_one (n : ℕ) (d : CompleteDecoration) : capDensity n d ≤ 1 := min_le_right _ _

theorem capDensity_lt_top (n : ℕ) (d : CompleteDecoration) : capDensity n d < ∞ :=
  lt_of_le_of_lt (capDensity_le_one n d) (by simp)

theorem capDensity_real_le_one (n : ℕ) (d : CompleteDecoration) : (capDensity n d).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞) (capDensity_le_one n d)

theorem integral_real_cap (n : ℕ) :
    (∫ d, (capDensity n d).toReal ∂infiniteCompleteDecorationLaw) = (capMass n).toReal :=
  integral_toReal (measurable_capDensity n).aemeasurable
    (Eventually.of_forall (capDensity_lt_top n))

theorem capMass_le_one [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (n : ℕ) : capMass n ≤ 1 := by
  letI := NativeQ.infiniteCompleteLaw_probability_of_finite ht (expectedChildren_ne_top_of_fivehalves hm)
  calc
    _ ≤ ∫⁻ _ : CompleteDecoration, (1:ℝ≥0∞) ∂infiniteCompleteDecorationLaw :=
      lintegral_mono (capDensity_le_one n)
    _ = 1 := by rw [lintegral_one,measure_univ]

theorem commonMassDeficit_nonneg [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞) (n : ℕ) :
    0≤commonMassDeficit n := by
  unfold commonMassDeficit
  have h := ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ∞) (capMass_le_one ht hm n)
  simp only [ENNReal.toReal_one] at h
  linarith

theorem cap_real_pointwise [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2))))
    (d : CompleteDecoration) : Tendsto (fun n : ℕ => (capDensity n d).toReal) atTop (𝓝 (1:ℝ)) := by
  have h := (likelihood_tendsto ht hm c hc hReg C hC hF d).min
    (tendsto_const_nhds (x := (1:ℝ≥0∞)))
  simp only [min_self] at h
  have hR := (ENNReal.tendsto_toReal (by simp : (1:ℝ≥0∞) ≠ ∞)).comp h
  simp only [ENNReal.toReal_one] at hR
  exact hR.congr' (Eventually.of_forall (fun n => rfl))

theorem capMass_real_tendsto [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    Tendsto (fun n : ℕ => (capMass n).toReal) atTop (𝓝 (1:ℝ)) := by
  letI := NativeQ.infiniteCompleteLaw_probability_of_finite ht (expectedChildren_ne_top_of_fivehalves hm)
  have h := tendsto_integral_of_dominated_convergence (μ := infiniteCompleteDecorationLaw)
    (fun _ : CompleteDecoration => (1:ℝ))
    (fun n => (measurable_capDensity n).ennreal_toReal.aestronglyMeasurable)
    (integrable_const (1:ℝ))
    (fun n => Eventually.of_forall (fun d => by
      rw [Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
      exact capDensity_real_le_one n d))
    (Eventually.of_forall (fun d => cap_real_pointwise ht hm c hc hReg C hC hF d))
  simpa only [integral_real_cap,integral_const,probReal_univ,smul_eq_mul,one_mul] using h

theorem commonMassDeficit_tendsto [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2)))) :
    Tendsto commonMassDeficit atTop (𝓝 (0:ℝ)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (capMass_real_tendsto ht hm c hc hReg C hC hF)
  simp only [sub_self] at h
  exact h.congr' (Eventually.of_forall (fun n => rfl))

end WP.V5.Brownian.BC.RootTV
