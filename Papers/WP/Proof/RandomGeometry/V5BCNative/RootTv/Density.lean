import Papers.WP.Proof.RandomGeometry.V5BCNative.RootNormalizer.All

/-! Own pointwise convergence of the literal full native decoration density.
All root marks and finite other children remain in CompleteDecoration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootTV
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot StarFactor ChildLaw RootEnvelope
open WP.V5.Brownian.BC.Convolution WP.V5.Brownian.BC.RootNormalizer

theorem native_normalizer_ne_top [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (n : ℕ) : rootNormalizer n ≠ ∞ := by
  letI := finiteForestLaw_probability NativeQ.raw_biased_mass_ne_zero ht
  unfold rootNormalizer
  exact measure_ne_top _ _

theorem likelihood_ne_top [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (n : ℕ) (hn : 2≤n) (d : CompleteDecoration) : rootLikelihood n d ≠ ∞ := by
  classical
  unfold rootLikelihood
  split_ifs
  · have hE := expectedChildren_ne_top_of_fivehalves hm
    have hf := ordinaryLeafMass_ne_top (n-completeSideMass d)
    have hZ := ne_of_gt (NativeQ.rootNormalizer_pos n hn ht)
    finiteness
  · simp

open Classical in
theorem likelihood_toReal (n : ℕ) (d : CompleteDecoration) :
    (rootLikelihood n d).toReal = if n/2 < n-completeSideMass d then
      expectedChildren.toReal * (ordinaryLeafMass (n-completeSideMass d)).toReal /
        (rootNormalizer n).toReal else 0 := by
  unfold rootLikelihood
  split_ifs <;> simp only [ENNReal.toReal_div,ENNReal.toReal_mul,ENNReal.toReal_zero]

theorem likelihood_real_tendsto [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2))))
    (d : CompleteDecoration) : Tendsto (fun n : ℕ => (rootLikelihood n d).toReal) atTop (𝓝 (1:ℝ)) := by
  classical
  have hs := actual_ordinary_shift_ratio (completeSideMass d) c hc hReg
  have hz := native_root_normalizer_asymptotic ht hm c hc hReg C hC hF
  have h := hs.div hz (by norm_num : (1:ℝ) ≠ 0)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2*completeSideMass d+2)] with n hn
  have hn2 : 2≤n := by omega
  have hguard : n/2 < n-completeSideMass d := by omega
  have hE := ENNReal.toReal_pos (ne_of_gt (NativeQ.expectedChildren_pos_of_finite ht))
    (expectedChildren_ne_top_of_fivehalves hm)
  have hf := ENNReal.toReal_pos (ne_of_gt (NativeQ.ordinaryLeafMass_pos n (by omega)))
    (ordinaryLeafMass_ne_top n)
  have hZ := ENNReal.toReal_pos (ne_of_gt (NativeQ.rootNormalizer_pos n hn2 ht)) (native_normalizer_ne_top ht n)
  change ((ordinaryLeafMass (n-completeSideMass d)).toReal / (ordinaryLeafMass n).toReal) /
    ((rootNormalizer n).toReal / (expectedChildren.toReal * (ordinaryLeafMass n).toReal)) =
      (rootLikelihood n d).toReal
  rw [likelihood_toReal,if_pos hguard]
  field_simp [hE.ne',hf.ne',hZ.ne']

theorem likelihood_tendsto [IsProbabilityMeasure ordinaryChildLaw]
    (ht : biasedRootPatchMeasure univ ≠ ∞) (hm : rootFiveHalvesMoment ≠ ∞)
    (c : ℝ) (hc : 0<c)
    (hReg : Tendsto (fun n : ℕ => (ordinaryLeafMass n).toReal / (n:ℝ)^(-((3:ℝ)/2))) atTop (𝓝 c))
    (C : ℝ) (hC : 0≤C)
    (hF : ∀ k, 0<k → ordinaryLeafMass k ≤ ENNReal.ofReal (C*(k:ℝ)^(-((3:ℝ)/2))))
    (d : CompleteDecoration) : Tendsto (fun n : ℕ => rootLikelihood n d) atTop (𝓝 (1:ℝ≥0∞)) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (likelihood_real_tendsto ht hm c hc hReg C hC hF d)
  simp only [ENNReal.ofReal_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact ENNReal.ofReal_toReal (likelihood_ne_top ht hm n hn d)

end WP.V5.Brownian.BC.RootTV
