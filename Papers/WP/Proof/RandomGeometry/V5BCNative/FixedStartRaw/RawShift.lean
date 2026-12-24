import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartRaw.RawMaxima

/-! Exact original raw-label shift comparison, including BOTH endpoint
increments. The terminal increment is not silently discarded. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.FixedStartRaw
open Common SpineKernel StationaryPath StationaryMaximum StationaryRawAdapter FixedStartTail
open WP.Probability.SpineClassicalProposal

lemma actual_raw_sum_shift (ω : Trajectory) (k : ℕ) :
    trajectoryLabel ω k-trajectoryLabel (leftShift ω) k=rawIncrement 0 ω-rawIncrement k ω := by
  have h := Finset.sum_range_succ' (fun i => stepLabelIncrement (ω i)) k
  rw [Finset.sum_range_succ] at h
  change trajectoryLabel ω k+rawIncrement k ω=trajectoryLabel (leftShift ω) k+rawIncrement 0 ω at h
  linarith

def rawShiftError (n : ℕ) (ω : Trajectory) : ℝ := 2*scaledMaxJump rawIncrement n 2 ω

lemma rawShiftError_nonneg (n : ℕ) (ω : Trajectory) : 0 ≤ rawShiftError n ω :=
  mul_nonneg (by norm_num) (actual_raw_maximum_nonneg n 2 ω)

lemma actual_raw_shift_uniform_error (n : ℕ) (ω : Trajectory) (t : Time) :
    |(rawLabelPath n (leftShift ω)).val t-(rawLabelPath n ω).val t| ≤ rawShiftError n ω := by
  rw [abs_sub_comm,rawLabelPath_val,rawLabelPath_val,←sub_div,actual_raw_sum_shift,
    abs_div,abs_of_pos (show (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ) by positivity)]
  rw [rawShiftError,scaledMaxJump_eq_maxAbs]
  have hfloor : ⌊((n+1 : ℕ) : ℝ)*2⌋₊=(n+1)*2 := by
    rw [show ((n+1 : ℕ) : ℝ)*2=(((n+1)*2 : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have hk : ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊ ≤ n+1 := by
    exact (Nat.floor_mono (mul_le_mul_of_nonneg_left t.property.2 (by positivity))).trans
      (by rw [mul_one,Nat.floor_natCast])
  have h0 := abs_le_maxAbs ((n+1)*2) (fun i => rawIncrement i ω) 0 (by omega)
  have hK := abs_le_maxAbs ((n+1)*2) (fun i => rawIncrement i ω)
    ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊ (by omega)
  rw [hfloor]
  have hh : |rawIncrement 0 ω-rawIncrement ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊ ω| ≤
      2*maxAbs ((n+1)*2) (fun i => rawIncrement i ω) :=
    (abs_sub _ _).trans (by linarith)
  calc
    _ ≤ (2*maxAbs ((n+1)*2) (fun i => rawIncrement i ω))/Real.sqrt ((n+1 : ℕ) : ℝ) :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ))).mpr hh
    _ = _ := by ring

lemma actual_raw_shift_j1_error (n : ℕ) (ω : Trajectory) :
    j1EDist (rawLabelPath n (leftShift ω)) (rawLabelPath n ω) ≤ ENNReal.ofReal (rawShiftError n ω) := by
  apply iInf_le_of_le (OrderIso.refl Time)
  have hc : clockError (OrderIso.refl Time)=0 := by simp [clockError]
  rw [hc]
  apply max_le zero_le
  apply iSup_le
  intro t
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (actual_raw_shift_uniform_error n ω t)

theorem actual_post_first_raw_shift_error (θ : SpineType) :
    (∀ n, Integrable (rawShiftError n) (postFirstRawLaw θ)) ∧
    Tendsto (fun n => ∫ ω, rawShiftError n ω ∂postFirstRawLaw θ) atTop (𝓝 0) := by
  have h := actual_post_first_raw_maximum θ 2 (by norm_num)
  refine ⟨fun n => (h.1 n).const_mul 2,?_⟩
  have ht := h.2.const_mul 2
  simpa only [rawShiftError,integral_const_mul,mul_zero] using ht

end WP.V5.Brownian.BC.FixedStartRaw
