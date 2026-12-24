import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalSourceFCLT.InitialVanishing

/-! Restoring the ORIGINAL Source first step. Its finite random increment
is truncated, not assumed integrable; the terminal increment is retained. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.OriginalSourceFCLT
open Common SpineKernel StationaryPath StationaryMaximum StationaryRawAdapter FixedStartTail FixedStartRaw
open WP.Probability.SpineClassicalProposal

def sourceTruncatedShiftError (n : ℕ) (ω : Trajectory) : ℝ :=
  truncatedInitialTerm (rawIncrement 0) n ω+scaledMaxJump rawIncrement n 1 (leftShift ω)

lemma measurable_raw_scaled_maximum (n : ℕ) (T : ℝ) : Measurable (scaledMaxJump rawIncrement n T) := by
  simpa only [←scaledMaxJump_eq_maxAbs] using
    (measurable_maxAbs rawIncrement measurable_rawIncrement ⌊((n+1 : ℕ) : ℝ)*T⌋₊).div_const
      (Real.sqrt ((n+1 : ℕ) : ℝ))

lemma actual_source_uniform_raw_shift (n : ℕ) (ω : Trajectory) (t : Time) :
    |(rawLabelPath n (leftShift ω)).val t-(rawLabelPath n ω).val t| ≤
      |rawIncrement 0 ω|/Real.sqrt ((n+1 : ℕ) : ℝ)+scaledMaxJump rawIncrement n 1 (leftShift ω) := by
  rw [abs_sub_comm,rawLabelPath_val,rawLabelPath_val,←sub_div,actual_raw_sum_shift,
    abs_div,abs_of_pos (show (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ) by positivity),
    scaledMaxJump_eq_maxAbs,mul_one,Nat.floor_natCast,←add_div]
  apply (div_le_div_iff_of_pos_right (show (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ) by positivity)).mpr
  let k := ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊
  have hk : k ≤ n+1 := by
    exact (Nat.floor_mono (mul_le_mul_of_nonneg_left t.property.2 (by positivity))).trans
      (by rw [mul_one,Nat.floor_natCast])
  change |rawIncrement 0 ω-rawIncrement k ω| ≤ |rawIncrement 0 ω|+
    maxAbs (n+1) (fun i => rawIncrement i (leftShift ω))
  by_cases h0 : k=0
  · rw [h0,sub_self,abs_zero]
    exact add_nonneg (abs_nonneg _) (maxAbs_nonneg _ _)
  · have hi : k-1 < n+1 := by omega
    have he : rawIncrement k ω=rawIncrement (k-1) (leftShift ω) := by
      change stepLabelIncrement (ω k)=stepLabelIncrement (ω ((k-1)+1))
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
    rw [he]
    have hK := abs_le_maxAbs (n+1) (fun i => rawIncrement i (leftShift ω)) (k-1) hi
    exact (abs_sub _ _).trans (by linarith)

lemma actual_source_j1_shift (n : ℕ) (ω : Trajectory) :
    j1EDist (rawLabelPath n (leftShift ω)) (rawLabelPath n ω) ≤
      ENNReal.ofReal (|rawIncrement 0 ω|/Real.sqrt ((n+1 : ℕ) : ℝ)+
        scaledMaxJump rawIncrement n 1 (leftShift ω)) := by
  apply iInf_le_of_le (OrderIso.refl Time)
  have hc : clockError (OrderIso.refl Time)=0 := by simp [clockError]
  rw [hc]
  apply max_le zero_le
  apply iSup_le
  intro t
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (actual_source_uniform_raw_shift n ω t)

lemma min_one_add_bound (a b : ℝ) (hb : 0 ≤ b) :
    min 1 (a+b) ≤ min 1 a+b := by
  by_cases h : 1 ≤ a
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right (le_of_not_ge h)]
    exact min_le_right _ _

theorem actual_source_truncated_shift_mean (θ : SpineType) (S : ClassicalSpineSource θ) :
    (∀ n, Integrable (fun ω => sourceTruncatedShiftError n ω.val) S.probability) ∧
    Tendsto (fun n => ∫ ω, sourceTruncatedShiftError n ω.val ∂S.probability) atTop (𝓝 0) := by
  let X : Spine θ.val → ℝ := fun ω => rawIncrement 0 ω.val
  have hX : Measurable X := (measurable_rawIncrement 0).comp measurable_subtype_coe
  have hS : Measurable (fun ω : Spine θ.val => leftShift ω.val) :=
    measurable_leftShift_trajectory.comp measurable_subtype_coe
  have hmax := actual_post_first_raw_maximum θ 1 (by norm_num)
  have hi (n : ℕ) : Integrable (fun ω : Spine θ.val => scaledMaxJump rawIncrement n 1 (leftShift ω.val))
      S.probability := by
    have hm : Integrable (scaledMaxJump rawIncrement n 1)
        (S.probability.map (fun ω => leftShift ω.val)) := by
      rw [actual_source_first_tail]
      exact hmax.1 n
    exact (integrable_map_measure (measurable_raw_scaled_maximum n 1).aestronglyMeasurable hS.aemeasurable).mp hm
  have he (n : ℕ) : (∫ ω : Spine θ.val, scaledMaxJump rawIncrement n 1 (leftShift ω.val) ∂S.probability)=
      ∫ ω, scaledMaxJump rawIncrement n 1 ω ∂postFirstRawLaw θ := by
    calc
      _ = ∫ ω, scaledMaxJump rawIncrement n 1 ω
          ∂S.probability.map (fun ω => leftShift ω.val) :=
        (integral_map hS.aemeasurable (measurable_raw_scaled_maximum n 1).aestronglyMeasurable).symm
      _ = _ := by rw [actual_source_first_tail]
  have ht := (truncatedInitialTerm_mean_zero S.probability X hX).add hmax.2
  have hsum (n : ℕ) : (∫ ω, sourceTruncatedShiftError n ω.val ∂S.probability)=
      (∫ ω, truncatedInitialTerm X n ω ∂S.probability)+
        (∫ ω, scaledMaxJump rawIncrement n 1 ω ∂postFirstRawLaw θ) := by
    rw [←he n]
    exact integral_add (integrable_truncatedInitialTerm S.probability X hX n) (hi n)
  refine ⟨fun n => (integrable_truncatedInitialTerm S.probability X hX n).add (hi n),?_⟩
  simpa only [←hsum,zero_add] using ht

end WP.V5.Brownian.BC.OriginalSourceFCLT
