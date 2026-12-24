import Papers.WP.Proof.Spectral.Huang.PositiveDensityRadon.Riesz
import Papers.WP.Proof.Spectral.Huang.ActualEta.LocalUniqueness

/-! Compact smooth weighting reduces locally finite open-domain measure
uniqueness to the already proved finite smooth-test uniqueness lemma. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.PositiveDensityRadon
open PositiveDensityLimit CriticalMeanProof Set MeasureTheory TopologicalSpace
open scoped _root_.Topology CompactlySupported

def smoothWeightedReal (mu : Measure AboveOne) (chi : MultiplierTest) : Measure ℝ :=
  (mu.withDensity (fun x : AboveOne => ENNReal.ofReal (chi x))).map Subtype.val

lemma smooth_weighted_real_finite (mu : Measure AboveOne) [IsLocallyFiniteMeasure mu]
    (chi : MultiplierTest) : IsFiniteMeasure (smoothWeightedReal mu chi) := by
  have hi : Integrable (fun x : AboveOne => chi x) mu :=
    (smoothRestriction chi).continuous.integrable_of_hasCompactSupport (smoothRestriction chi).hasCompactSupport
  let : IsFiniteMeasure (mu.withDensity (fun x : AboveOne => ENNReal.ofReal (chi x))) :=
    isFiniteMeasure_withDensity_ofReal hi.2
  unfold smoothWeightedReal
  infer_instance

lemma smooth_weighted_real_integral (mu : Measure AboveOne) (chi : MultiplierTest)
    (hchi : ∀ x : ℝ,0≤chi x) (f : ℝ → ℝ) :
    (∫ x : ℝ,f x ∂smoothWeightedReal mu chi)=∫ x : AboveOne,chi x*f x ∂mu := by
  have hEmb : MeasurableEmbedding (Subtype.val : AboveOne → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hc : Measurable (fun x : AboveOne => ENNReal.ofReal (chi x)) :=
    (chi.continuous.comp continuous_subtype_val).measurable.ennreal_ofReal
  have htop : ∀ᵐ x : AboveOne ∂mu,ENNReal.ofReal (chi x)<⊤ := ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  rw [smoothWeightedReal,hEmb.integral_map]
  rw [integral_withDensity_eq_integral_toReal_smul hc htop]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change (ENNReal.ofReal (chi x)).toReal*f x=chi x*f x
  rw [ENNReal.toReal_ofReal (hchi x)]

lemma smooth_weighted_real_eq_of_tests
    (mu nu : Measure AboveOne) [IsLocallyFiniteMeasure mu] [IsLocallyFiniteMeasure nu]
    (hTests : ∀ phi : MultiplierTest,(∫ x : AboveOne,phi x ∂mu)=(∫ x : AboveOne,phi x ∂nu))
    (chi : MultiplierTest) (hchi : ∀ x : ℝ,0≤chi x) :
    smoothWeightedReal mu chi=smoothWeightedReal nu chi := by
  let : IsFiniteMeasure (smoothWeightedReal mu chi) := smooth_weighted_real_finite mu chi
  let : IsFiniteMeasure (smoothWeightedReal nu chi) := smooth_weighted_real_finite nu chi
  apply ActualEta.finite_measure_eq_of_smooth_tests_on univ isOpen_univ
  · simp only [compl_univ,measure_empty]
  · simp only [compl_univ,measure_empty]
  · intro f hf _hfc _hfs
    let phi : MultiplierTest :=
      ⟨fun x => chi x*f x,chi.contDiff.mul hf,chi.hasCompactSupport.mul_right,
        tsupport_mul_subset_left.trans chi.tsupport_subset⟩
    rw [smooth_weighted_real_integral mu chi hchi,smooth_weighted_real_integral nu chi hchi]
    exact hTests phi

lemma restrict_weighted_eq_of_one (mu : Measure AboveOne) (chi : MultiplierTest)
    (K : Set AboveOne) (hK : MeasurableSet K) (hone : ∀ x∈K,chi x=1) :
    (mu.withDensity (fun x : AboveOne => ENNReal.ofReal (chi x))).restrict K=mu.restrict K := by
  rw [restrict_withDensity hK]
  calc
    _ = (mu.restrict K).withDensity 1 := by
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hK] with x hx
      simp only [hone x hx,ENNReal.ofReal_one,Pi.one_apply]
    _ = _ := withDensity_one

end WP.V5.Spectral.PositiveDensityRadon
