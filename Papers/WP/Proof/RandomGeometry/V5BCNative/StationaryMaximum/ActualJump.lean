import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMaximum.MeanBounds
import Papers.WP.Proof.Probability.V5SpineClassicalProposal.WhittTarget

/-! SAME actual stationary full-step increments, literal Whitt maxima. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.BC.StationaryMaximum
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryPath
open WP.Probability.SpineClassicalProposal

lemma actual_increment_measurable (g : SpineType → ℝ) (hg : Measurable g) (i : ℕ) :
    Measurable (pathIncrement g i) :=
  (measurable_chainIncrement g hg).comp
    ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)))

lemma actual_increment_square_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (i : ℕ) :
    Integrable (fun ω => (pathIncrement g i ω)^2) stationaryRawLaw :=
  (memLp_two_iff_integrable_sq (actual_increment_measurable g hg i).aestronglyMeasurable).mp
    (actual_path_increment_memLp g hg hL2 i)

lemma actual_increment_identical_law (g : SpineType → ℝ) (hg : Measurable g) (i : ℕ) :
    stationaryRawLaw.map (pathIncrement g i)=stationaryRawLaw.map (pathIncrement g 0) := by
  calc
    _ = (stationaryRawLaw.map (fun ω => (ω i,ω (i+1)))).map (chainIncrement g) :=
      (Measure.map_map (measurable_chainIncrement g hg)
        ((measurable_pi_apply i).prodMk (measurable_pi_apply (i+1)))).symm
    _ = stationaryAdjacentLaw.map (chainIncrement g) := by rw [actual_stationary_adjacent_pair]
    _ = (stationaryRawLaw.map (fun ω => (ω 0,ω 1))).map (chainIncrement g) := by
      rw [actual_stationary_adjacent_pair]
    _ = _ := Measure.map_map (measurable_chainIncrement g hg)
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))

lemma scaledMaxJump_eq_maxAbs {Ω : Type} (X : ℕ → Ω → ℝ) (n : ℕ) (T : ℝ) (ω : Ω) :
    scaledMaxJump X n T ω=
      maxAbs ⌊((n+1 : ℕ) : ℝ)*T⌋₊ (fun i => X i ω)/Real.sqrt ((n+1 : ℕ) : ℝ) := by
  rw [scaledMaxJump,←maxAbs_eq_sSup]

lemma actual_max_jump_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (n : ℕ) (T : ℝ) :
    Integrable (scaledMaxJump (pathIncrement g) n T) stationaryRawLaw := by
  have h := (maxAbs_integrable stationaryRawLaw (pathIncrement g)
    (actual_increment_measurable g hg) (actual_increment_square_integrable g hg hL2)
    ⌊((n+1 : ℕ) : ℝ)*T⌋₊).div_const (Real.sqrt ((n+1 : ℕ) : ℝ))
  simpa only [←scaledMaxJump_eq_maxAbs] using h

theorem actual_expected_maximum_jump (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (T : ℝ) (hT : 0 ≤ T) :
    (∀ n : ℕ, Integrable (scaledMaxJump (pathIncrement g) n T) stationaryRawLaw) ∧
    Tendsto (fun n => ∫ ω, scaledMaxJump (pathIncrement g) n T ω ∂stationaryRawLaw)
      atTop (𝓝 0) := by
  refine ⟨fun n => actual_max_jump_integrable g hg hL2 n T,?_⟩
  simpa only [←scaledMaxJump_eq_maxAbs] using
    normalized_maximum_mean_tendsto stationaryRawLaw (pathIncrement g)
      (actual_increment_measurable g hg) (actual_increment_square_integrable g hg hL2)
      (actual_increment_identical_law g hg) T hT

/-- Stronger square-maximum estimate retained for genuine fixed-start
L2-density transport; no such transport is assumed here. -/
theorem actual_expected_maximum_jump_square (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (T : ℝ) (hT : 0 ≤ T) :
    Tendsto (fun n => ∫ ω, (scaledMaxJump (pathIncrement g) n T ω)^2 ∂stationaryRawLaw)
      atTop (𝓝 0) := by
  have he (n : ℕ) : (∫ ω, (scaledMaxJump (pathIncrement g) n T ω)^2 ∂stationaryRawLaw)=
      (∫ ω, (maxAbs ⌊((n+1 : ℕ) : ℝ)*T⌋₊ (fun i => pathIncrement g i ω))^2
        ∂stationaryRawLaw)/((n+1 : ℕ) : ℝ) := by
    simp_rw [scaledMaxJump_eq_maxAbs,div_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ ((n+1 : ℕ) : ℝ) by positivity)]
    exact integral_div _ _
  simpa only [he] using normalized_maximum_square_tendsto stationaryRawLaw (pathIncrement g)
    (actual_increment_measurable g hg) (actual_increment_square_integrable g hg hL2)
    (actual_increment_identical_law g hg) T hT

end WP.V5.Brownian.BC.StationaryMaximum
