import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMaximum.ActualJump

/-! The genuine same-path g(theta_i) coboundary, including both grid endpoints. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryMaximum
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryPath
open WP.Probability.SpineClassicalProposal

def correctionFamily (g : SpineType → ℝ) (i : ℕ) (ω : Trajectory) : ℝ := g (nextAngle (ω i))
lemma correctionFamily_measurable (g : SpineType → ℝ) (hg : Measurable g) (i : ℕ) :
    Measurable (correctionFamily g i) := hg.comp (measurable_nextAngle.comp (measurable_pi_apply i))

lemma actual_path_nextAngle_preserving (i : ℕ) :
    MeasurePreserving (fun ω : Trajectory => nextAngle (ω i)) stationaryRawLaw actualStationaryMeasure := by
  refine ⟨measurable_nextAngle.comp (measurable_pi_apply i),?_⟩
  calc
    _ = (stationaryRawLaw.map (fun ω => ω i)).map nextAngle :=
      (Measure.map_map measurable_nextAngle (measurable_pi_apply i)).symm
    _ = stationaryStepLaw.map nextAngle := by rw [actual_stationary_full_step_marginal]
    _ = _ := stationary_step_nextAngle_map

lemma actual_correction_memLp (g : SpineType → ℝ) (hL2 : MemLp g 2 actualStationaryMeasure) (i : ℕ) :
    MemLp (correctionFamily g i) 2 stationaryRawLaw :=
  hL2.comp_measurePreserving (actual_path_nextAngle_preserving i)

lemma actual_correction_square_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (i : ℕ) :
    Integrable (fun ω => (correctionFamily g i ω)^2) stationaryRawLaw :=
  (memLp_two_iff_integrable_sq (correctionFamily_measurable g hg i).aestronglyMeasurable).mp
    (actual_correction_memLp g hL2 i)

lemma actual_correction_identical_law (g : SpineType → ℝ) (hg : Measurable g) (i : ℕ) :
    stationaryRawLaw.map (correctionFamily g i)=stationaryRawLaw.map (correctionFamily g 0) := by
  calc
    _ = (stationaryRawLaw.map (fun ω => nextAngle (ω i))).map g :=
      (Measure.map_map hg (measurable_nextAngle.comp (measurable_pi_apply i))).symm
    _ = actualStationaryMeasure.map g := by rw [(actual_path_nextAngle_preserving i).map_eq]
    _ = (stationaryRawLaw.map (fun ω => nextAngle (ω 0))).map g := by
      rw [(actual_path_nextAngle_preserving 0).map_eq]
    _ = _ := Measure.map_map hg (measurable_nextAngle.comp (measurable_pi_apply 0))

lemma actual_correction_maximum (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (T : ℝ) (hT : 0 ≤ T) :
    (∀ n : ℕ, Integrable (scaledMaxJump (correctionFamily g) n T) stationaryRawLaw) ∧
    Tendsto (fun n => ∫ ω, scaledMaxJump (correctionFamily g) n T ω ∂stationaryRawLaw)
      atTop (𝓝 0) := by
  have hX := correctionFamily_measurable g hg
  have h2 := actual_correction_square_integrable g hg hL2
  refine ⟨fun n => ?_,?_⟩
  · simpa only [←scaledMaxJump_eq_maxAbs] using
      (maxAbs_integrable stationaryRawLaw (correctionFamily g) hX h2
        ⌊((n+1 : ℕ) : ℝ)*T⌋₊).div_const (Real.sqrt ((n+1 : ℕ) : ℝ))
  · simpa only [←scaledMaxJump_eq_maxAbs] using
      normalized_maximum_mean_tendsto stationaryRawLaw (correctionFamily g) hX h2
        (actual_correction_identical_law g hg) T hT

def uniformCoboundary (g : SpineType → ℝ) (n : ℕ) (T : ℝ) (ω : Trajectory) : ℝ :=
  maxAbs (⌊((n+1 : ℕ) : ℝ)*T⌋₊+1)
    (fun i => correctionFamily g i ω-correctionFamily g 0 ω)/Real.sqrt ((n+1 : ℕ) : ℝ)

lemma uniformCoboundary_nonneg (g : SpineType → ℝ) (n : ℕ) (T : ℝ) (ω : Trajectory) :
    0 ≤ uniformCoboundary g n T ω := div_nonneg (maxAbs_nonneg _ _) (Real.sqrt_nonneg _)

lemma uniformCoboundary_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (n : ℕ) (T : ℝ) :
    Integrable (uniformCoboundary g n T) stationaryRawLaw := by
  have hm (i : ℕ) : Measurable (fun ω => correctionFamily g i ω-correctionFamily g 0 ω) :=
    (correctionFamily_measurable g hg i).sub (correctionFamily_measurable g hg 0)
  have h2 (i : ℕ) : Integrable (fun ω => (correctionFamily g i ω-correctionFamily g 0 ω)^2) stationaryRawLaw :=
    (memLp_two_iff_integrable_sq (hm i).aestronglyMeasurable).mp
      ((actual_correction_memLp g hL2 i).sub (actual_correction_memLp g hL2 0))
  exact (maxAbs_integrable stationaryRawLaw _ hm h2 _).div_const _

lemma uniformCoboundary_le (g : SpineType → ℝ) (n : ℕ) (T : ℝ) (hT : 0 ≤ T) (ω : Trajectory) :
    uniformCoboundary g n T ω ≤ 2*scaledMaxJump (correctionFamily g) n (T+1) ω := by
  let N : ℝ := ((n+1 : ℕ) : ℝ)
  let m : ℕ := ⌊N*T⌋₊
  let M : ℕ := ⌊N*(T+1)⌋₊
  let C : ℝ := maxAbs M (fun i => correctionFamily g i ω)
  have hN : 0 < N := by dsimp [N];positivity
  have he : M=m+(n+1) := by
    dsimp only [M,m]
    rw [mul_add,mul_one]
    exact Nat.floor_add_natCast (mul_nonneg (le_of_lt hN) hT) (n+1)
  have hM : m+1 ≤ M := by omega
  have hC : 0 ≤ C := maxAbs_nonneg _ _
  have hb : maxAbs (m+1) (fun i => correctionFamily g i ω-correctionFamily g 0 ω) ≤ 2*C := by
    apply maxAbs_le _ _ (by positivity)
    intro i hi
    have hiC : |correctionFamily g i ω| ≤ C := abs_le_maxAbs M (fun j => correctionFamily g j ω) i (by omega)
    have h0C : |correctionFamily g 0 ω| ≤ C := abs_le_maxAbs M (fun j => correctionFamily g j ω) 0 (by omega)
    exact (abs_sub _ _).trans (by linarith)
  calc
    _ ≤ (2*C)/Real.sqrt N := (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr hN)).mpr hb
    _ = 2*(C/Real.sqrt N) := by ring
    _ = _ := by rw [scaledMaxJump_eq_maxAbs]

/-- Expected uniform coboundary on every compact time window, with BOTH
endpoints and exact floor(N*T), tends to zero. -/
theorem actual_uniform_coboundary_vanish (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (T : ℝ) (hT : 0 ≤ T) :
    (∀ n : ℕ, Integrable (uniformCoboundary g n T) stationaryRawLaw) ∧
    Tendsto (fun n => ∫ ω, uniformCoboundary g n T ω ∂stationaryRawLaw) atTop (𝓝 0) := by
  have hu := actual_correction_maximum g hg hL2 (T+1) (by linarith)
  refine ⟨fun n => uniformCoboundary_integrable g hg hL2 n T,?_⟩
  have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2)).mul hu.2
  simp only [mul_zero] at hl
  apply squeeze_zero (fun n => integral_nonneg (uniformCoboundary_nonneg g n T)) _ hl
  intro n
  calc
    _ ≤ ∫ ω, 2*scaledMaxJump (correctionFamily g) n (T+1) ω ∂stationaryRawLaw :=
      integral_mono (uniformCoboundary_integrable g hg hL2 n T) ((hu.1 n).const_mul 2)
        (uniformCoboundary_le g n T hT)
    _ = _ := integral_const_mul _ _

/-- Actual corrector witness, with all expected-jump/square/coboundary inputs
proved on the SAME actual stationary trajectory. No given-limit-law premise. -/
theorem actual_stationary_maximum_inputs :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
      ∀ T : ℝ, 0 ≤ T →
        (∀ n : ℕ, Integrable (scaledMaxJump (pathIncrement g) n T) stationaryRawLaw) ∧
        Tendsto (fun n => ∫ ω, scaledMaxJump (pathIncrement g) n T ω ∂stationaryRawLaw) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ ω, (scaledMaxJump (pathIncrement g) n T ω)^2 ∂stationaryRawLaw) atTop (𝓝 0) ∧
        (∀ n : ℕ, Integrable (uniformCoboundary g n T) stationaryRawLaw) ∧
        Tendsto (fun n => ∫ ω, uniformCoboundary g n T ω ∂stationaryRawLaw) atTop (𝓝 0) := by
  obtain ⟨g,hg,hL2,_h0,_hP,_hr,_hDs,_hpos⟩ := actual_stationary_corrector_inputs
  refine ⟨g,hg,hL2,?_⟩
  intro T hT
  have hj := actual_expected_maximum_jump g hg hL2 T hT
  have hc := actual_uniform_coboundary_vanish g hg hL2 T hT
  exact ⟨hj.1,hj.2,actual_expected_maximum_jump_square g hg hL2 T hT,hc.1,hc.2⟩

end WP.V5.Brownian.BC.StationaryMaximum
