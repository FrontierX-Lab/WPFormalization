import Papers.WP.Proof.RandomGeometry.V5BCNative.PrefixUniform.TransitionBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.CompactCoefficient.UniformCoefficient
import Papers.WP.Proof.RandomGeometry.V5BCNative.TerminalDictionary.SourceTerminal
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.PrefixMeasurability

/-! Uniform positive-depth domination of SAME actual full-side-tree prefix
terminal types. h=0 is not assigned a density; its root remains fixed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace WP.V5.Brownian.BC.NativePrefixUniform
open Common Common.Followup WP.V5.Brownian.SpineKernel WP.V5.Brownian.TerminalDictionary

def HTypeMeasure : Measure ℝ :=
  (volume.restrict (Ico 0 Real.pi)).withDensity (fun b=>ENNReal.ofReal (H b))

theorem measurable_H : Measurable H := CompactCoefficient.continuous_H.measurable

theorem HTypeMeasure_lintegral (f : ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b,f b ∂HTypeMeasure)=∫⁻ b in Ico (0:ℝ) Real.pi,ENNReal.ofReal (H b)*f b :=
  lintegral_withDensity_eq_lintegral_mul _ measurable_H.ennreal_ofReal hf

theorem transition_H_domination : ∃ D:ℝ,0<D ∧
    ∀ θ:SpineType,spineTransitionMeasure θ≤ENNReal.ofReal D • HTypeMeasure := by
  obtain ⟨D,hD,hbound⟩ := spineTransitionDensity_uniform_H_bound
  refine ⟨D,hD,?_⟩
  intro θ
  rw [spineTransitionMeasure,HTypeMeasure,←withDensity_smul _ measurable_H.ennreal_ofReal]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem measurableSet_Ico] with b hb
  change ENNReal.ofReal (spineTransitionDensity θ.val b)≤ENNReal.ofReal D*ENNReal.ofReal (H b)
  rw [←ENNReal.ofReal_mul hD.le]
  exact ENNReal.ofReal_le_ofReal (hbound θ ⟨b,hb⟩)

theorem kernel_power_H_domination (D:ℝ)
    (hD:∀ θ:SpineType,spineTransitionMeasure θ≤ENNReal.ofReal D • HTypeMeasure) :
    ∀ h:ℕ,∀ θ:SpineType,
      ((actualSpineKernel^(h+1)) θ).map (Subtype.val:SpineType→ℝ)≤ENNReal.ofReal D • HTypeMeasure := by
  intro h
  induction h with
  | zero => intro θ;simpa only [Nat.zero_add,pow_one,actualSpineKernel_map] using hD θ
  | succ h ih =>
    intro θ
    apply Measure.le_iff.mpr
    intro B hB
    rw [Measure.map_apply measurable_subtype_coe hB,pow_succ]
    change ((actualSpineKernel^(h+1)) ∘ₖ actualSpineKernel) θ
      ((Subtype.val:SpineType→ℝ) ⁻¹' B)≤_
    rw [Kernel.comp_apply' _ _ _ (measurable_subtype_coe hB)]
    calc
      _ ≤ ∫⁻ _:SpineType,(ENNReal.ofReal D • HTypeMeasure) B ∂actualSpineKernel θ := by
        apply lintegral_mono
        intro β
        have hb:=Measure.le_iff.mp (ih β) B hB
        simpa only [Measure.map_apply measurable_subtype_coe hB] using hb
      _ = _ := by simp

theorem measurable_prefixTerminal (θ:ℝ) (h:ℕ) : Measurable (prefixTerminal θ h) :=
  (measurable_prefixTerminal_joint h).comp (measurable_const.prodMk measurable_id)

/-- Actual original prefix measure, not an arbitrary sequence of terminal laws. -/
theorem prefix_terminal_uniform_domination : ∃ D:ℝ,0<D ∧
    ∀ h:ℕ,∀ θ:SpineType,
      (prefixMeasure (h+1) θ.val).map (prefixTerminal θ.val (h+1))≤ENNReal.ofReal D • HTypeMeasure := by
  obtain ⟨D,hD,hm⟩:=transition_H_domination
  refine ⟨D,hD,?_⟩
  intro h θ
  rw [actual_prefix_terminal_map θ (h+1)]
  exact kernel_power_H_domination D hm h θ

theorem measurable_inverseH : Measurable (fun b => (ENNReal.ofReal (H b))⁻¹) :=
  measurable_H.ennreal_ofReal.inv

theorem HTypeMeasure_inverseH :
    (∫⁻ b,(ENNReal.ofReal (H b))⁻¹ ∂HTypeMeasure)=ENNReal.ofReal Real.pi := by
  rw [HTypeMeasure_lintegral _ measurable_inverseH]
  calc
    _ = ∫⁻ _:ℝ in Ico 0 Real.pi,(1:ℝ≥0∞) := by
      apply setLIntegral_congr_fun measurableSet_Ico
      intro b hb
      exact ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (H_pos_valid ⟨b,hb⟩)) ENNReal.ofReal_ne_top
    _ = _ := by simp [Real.volume_Ico]

theorem prefix_inverseH_bound (D:ℝ)
    (hD:∀ h:ℕ,∀ θ:SpineType,
      (prefixMeasure (h+1) θ.val).map (prefixTerminal θ.val (h+1))≤ENNReal.ofReal D • HTypeMeasure)
    (h:ℕ) (θ:SpineType) :
    (∫⁻ p,(ENNReal.ofReal (H (prefixTerminal θ.val (h+1) p)))⁻¹ ∂prefixMeasure (h+1) θ.val)≤
      ENNReal.ofReal D*ENNReal.ofReal Real.pi := by
  rw [←lintegral_map measurable_inverseH (measurable_prefixTerminal θ.val (h+1))]
  calc
    _ ≤ ∫⁻ b,(ENNReal.ofReal (H b))⁻¹ ∂ENNReal.ofReal D • HTypeMeasure :=
      lintegral_mono' (hD h θ) le_rfl
    _ = _ := by rw [lintegral_smul_measure,HTypeMeasure_inverseH,smul_eq_mul]

end WP.V5.Brownian.BC.NativePrefixUniform
