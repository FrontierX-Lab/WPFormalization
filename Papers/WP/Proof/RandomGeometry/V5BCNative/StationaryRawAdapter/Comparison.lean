import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryRawAdapter.Telescoping

/-! Genuine uniform/J1 comparison with the literal original raw-label path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryRawAdapter
open Common SpineKernel StationaryPath StationaryMartingale StationaryMaximum
open WP.Probability.SpineClassicalProposal WP.Probability.SpineStepPath

theorem actual_uniform_path_error (g : SpineType → ℝ) (n : ℕ) (ω : Trajectory) (t : Time) :
    |(stepPath (pathIncrement g) n ω).val t-(rawLabelPath n (leftShift ω)).val t| ≤
      uniformCoboundary g n 1 ω := by
  rw [corrected_minus_shifted_path,abs_div,
    abs_of_pos (show (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ) by positivity)]
  apply (div_le_div_iff_of_pos_right (show (0 : ℝ) < Real.sqrt ((n+1 : ℕ) : ℝ) by positivity)).mpr
  apply abs_le_maxAbs (⌊((n+1 : ℕ) : ℝ)*1⌋₊+1)
    (fun i => correctionFamily g i ω-correctionFamily g 0 ω) ⌊((n+1 : ℕ) : ℝ)*t.val⌋₊
  apply Nat.lt_succ_iff.mpr
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left t.property.2 (by positivity))

lemma actual_identity_matching_error (g : SpineType → ℝ) (n : ℕ) (ω : Trajectory) :
    matchingError (stepPath (pathIncrement g) n ω) (rawLabelPath n (leftShift ω))
      (OrderIso.refl Time) ≤ ENNReal.ofReal (uniformCoboundary g n 1 ω) := by
  apply iSup_le
  intro t
  rw [edist_dist,Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (actual_uniform_path_error g n ω t)

theorem actual_j1_distance_error (g : SpineType → ℝ) (n : ℕ) (ω : Trajectory) :
    j1EDist (stepPath (pathIncrement g) n ω) (rawLabelPath n (leftShift ω)) ≤
      ENNReal.ofReal (uniformCoboundary g n 1 ω) := by
  apply iInf_le_of_le (OrderIso.refl Time)
  have hc : clockError (OrderIso.refl Time)=0 := by simp [clockError]
  rw [hc]
  exact max_le zero_le (actual_identity_matching_error g n ω)

/-- Actual uniform error and its expected decay. No abstract distance or
wanted weak-law conclusion is assumed. -/
theorem actual_integrable_j1_error_bound (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    (∀ n : ℕ, Integrable (uniformCoboundary g n 1) stationaryRawLaw) ∧
    Tendsto (fun n => ∫ ω, uniformCoboundary g n 1 ω ∂stationaryRawLaw) atTop (𝓝 0) ∧
    (∀ n ω, j1EDist (stepPath (pathIncrement g) n ω) (rawLabelPath n (leftShift ω)) ≤
      ENNReal.ofReal (uniformCoboundary g n 1 ω)) :=
  ⟨(actual_uniform_coboundary_vanish g hg hL2 1 (by norm_num)).1,
    (actual_uniform_coboundary_vanish g hg hL2 1 (by norm_num)).2,actual_j1_distance_error g⟩

end WP.V5.Brownian.BC.StationaryRawAdapter
