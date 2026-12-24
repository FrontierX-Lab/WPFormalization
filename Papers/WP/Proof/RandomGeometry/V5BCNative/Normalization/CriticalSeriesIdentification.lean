import Papers.WP.Proof.RandomGeometry.V5BCNative.Normalization.CriticalInteriorIdentification
import Papers.WP.Proof.Volumes.CriticalPuiseux

/-! The actual critical series value is OWN: dominated Abel continuity meets
the genuine real inverse endpoint. No mass-one or desired-sum premise is used. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.BC.CriticalNormalization
open WP WP.Analysis CoefficientRoot Set Filter MeasureTheory
open WP.V5.BC (criticalZ)
open scoped Topology ENNReal

lemma scaledRealInverse_tendsto_critical_left :
    Tendsto scaledRealInverse (𝓝[<] xiCrit) (𝓝 criticalZ) := by
  have hmul:Real.pi^2*xiCrit=xCritical := by
    rw [←criticalXi_eq_native,WP.V5.BC.criticalXi]
    field_simp
  have harg:Tendsto (fun x:ℝ=>Real.pi^2*x) (𝓝[<] xiCrit) (𝓝[<] xCritical) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc:Continuous (fun x:ℝ=>Real.pi^2*x):=continuous_const.mul continuous_id
      have ht:Tendsto (fun x:ℝ=>Real.pi^2*x) (𝓝[<] xiCrit) (𝓝 (Real.pi^2*xiCrit)):=
        hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [hmul] at ht
      exact ht
    · filter_upwards [self_mem_nhdsWithin] with x hx
      change Real.pi^2*x<xCritical
      rw [←hmul]
      exact mul_lt_mul_of_pos_left (hx:x<xiCrit) (sq_pos_of_pos Real.pi_pos)
  have h:=(inverseY_tendsto_critical_left.comp harg).div_const (Real.pi^2)
  change Tendsto (fun x:ℝ=>inverseY (Real.pi^2*x)/Real.pi^2) _ (𝓝 (y₀/Real.pi^2))
  exact h

lemma actual_marked_real_tendsto_critical (θ:ℝ) :
    Tendsto (fun x:ℝ=>markedReal θ (scaledRealInverse x))
      (𝓝[<] xiCrit) (𝓝 (Fcrit θ)) := by
  have hc:Continuous (markedReal θ) :=
    Complex.continuous_re.comp ((markedEntire_entire θ).continuous.comp Complex.continuous_ofReal)
  have h:=hc.continuousAt.tendsto.comp scaledRealInverse_tendsto_critical_left
  have he:markedReal θ criticalZ=Fcrit θ := by
    change (markedEntire θ (criticalZ:ℂ)).re=Fcrit θ
    rw [markedEntire_critical,Complex.ofReal_re,criticalF_eq_native]
  simpa only [Function.comp_def,he] using h

lemma actual_critical_real_sum (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    (∑' N:ℕ,xiCrit^N*(treeCoefficient N θ).toReal)=Fcrit θ := by
  have hid:Tendsto (fun x:ℝ=>x) (𝓝[<] xiCrit) (𝓝[Icc 0 xiCrit] xiCrit) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds criticalXi_native_pos).filter_mono nhdsWithin_le_nhds] with x hx hpos
    exact ⟨hpos.le,(hx:x<xiCrit).le⟩
  have hs:=((actual_critical_real_series_continuous θ hθ).continuousWithinAt
    ⟨criticalXi_native_pos.le,le_rfl⟩).tendsto.comp hid
  have he:∀ᶠ x:ℝ in 𝓝[<] xiCrit,
      (∑' N:ℕ,x^N*(treeCoefficient N θ).toReal)=markedReal θ (scaledRealInverse x) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds criticalXi_native_pos).filter_mono nhdsWithin_le_nhds] with x hx hpos
    exact actual_real_series_subcritical θ hθ x ⟨hpos.le,hx⟩
  exact tendsto_nhds_unique hs ((actual_marked_real_tendsto_critical θ).congr' (he.mono (fun x hx=>hx.symm)))

lemma actual_critical_series_identification (θ:ℝ) (hθ:θ ∈ Ico 0 Real.pi) :
    treeSeries xiCrit θ=ENNReal.ofReal (Fcrit θ) := by
  calc
    treeSeries xiCrit θ=ENNReal.ofReal (∑' N:ℕ,xiCrit^N*(treeCoefficient N θ).toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun N=>mul_nonneg (pow_nonneg criticalXi_native_pos.le _) ENNReal.toReal_nonneg)
        (actual_critical_coefficient_summable θ hθ)]
      unfold treeSeries
      apply tsum_congr
      intro N
      rw [ENNReal.ofReal_mul (pow_nonneg criticalXi_native_pos.le _),
        ENNReal.ofReal_pow criticalXi_native_pos.le,
        ENNReal.ofReal_toReal (actual_treeCoefficient_finite N θ)]
    _=ENNReal.ofReal (Fcrit θ) := congrArg ENNReal.ofReal (actual_critical_real_sum θ hθ)

end WP.V5.Brownian.BC.CriticalNormalization
