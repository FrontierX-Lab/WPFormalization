import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.AngleProjection

/-! The genuine corrected stationary path increment, its true finite L2
variance and exact zero row mean. No martingale/FCLT conclusion is a field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryPath
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
open StationaryConditionalMean ActualPoissonAdapter

def chainIncrement (g : SpineType → ℝ) (p : SpineStep×SpineStep) : ℝ :=
  correctedIncrement g (parentProjection p)
def pathIncrement (g : SpineType → ℝ) (n : ℕ) (ω : Trajectory) : ℝ :=
  chainIncrement g (ω n,ω (n+1))

lemma measurable_chainIncrement (g : SpineType → ℝ) (hg : Measurable g) :
    Measurable (chainIncrement g) :=
  (measurable_correctedIncrement g hg).comp measurable_parentProjection

lemma actual_chain_increment_memLp (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) :
    MemLp (chainIncrement g) 2 stationaryAdjacentLaw :=
  (actual_corrected_increment_memLp_two g hg hL2).comp_measurePreserving parentProjection_preserving

lemma actual_path_increment_memLp (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (n : ℕ) :
    MemLp (pathIncrement g n) 2 stationaryRawLaw :=
  (actual_chain_increment_memLp g hg hL2).comp_measurePreserving
    ⟨(measurable_pi_apply n).prodMk (measurable_pi_apply (n+1)),actual_stationary_adjacent_pair n⟩

lemma actual_path_square_integral (g : SpineType → ℝ) (hg : Measurable g) (n : ℕ) :
    (∫ ω, (pathIncrement g n ω)^2 ∂stationaryRawLaw)=
      ∫ p, (correctedIncrement g p)^2 ∂parentStepLaw := by
  rw [←actual_adjacent_parent_projection,integral_map measurable_parentProjection.aemeasurable
    ((measurable_correctedIncrement g hg).pow_const 2).aestronglyMeasurable]
  rw [←actual_stationary_adjacent_pair n,integral_map
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1))).aemeasurable
    ((measurable_chainIncrement g hg).pow_const 2).aestronglyMeasurable]
  rfl

lemma actual_chain_row_zero (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure)
    (hP : ∀ᵐ θ ∂actualStationaryMeasure,
      g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) :
    ∀ᵐ s ∂stationaryStepLaw,
      Integrable (fun t => chainIncrement g (s,t)) (fullStepKernel s) ∧
        (∫ t, chainIncrement g (s,t) ∂fullStepKernel s)=0 := by
  have h := actual_poisson_corrected_row_zero g hg hL2 hP
  rw [←stationary_step_nextAngle_map] at h
  exact ae_of_ae_map measurable_nextAngle.aemeasurable h

/-- The SAME actual stationary trajectory has a genuine nondegenerate finite
corrected L2 increment and zero conditional row mean. Path martingality is
still a separate proof obligation, not silently assumed here. -/
theorem actual_stationary_corrector_inputs :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
      (∫ θ, g θ ∂actualStationaryMeasure)=0 ∧
      (∀ᵐ θ ∂actualStationaryMeasure,
        g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) ∧
      (∀ᵐ s ∂stationaryStepLaw,
        Integrable (fun t => chainIncrement g (s,t)) (fullStepKernel s) ∧
        (∫ t, chainIncrement g (s,t) ∂fullStepKernel s)=0) ∧
      (∀ n : ℕ, MemLp (pathIncrement g n) 2 stationaryRawLaw) ∧
      (∀ n : ℕ, 0 < ∫ ω, (pathIncrement g n ω)^2 ∂stationaryRawLaw) := by
  obtain ⟨ε,_hε,_hε1,_hm,g,hg,hL2,hg0,hP,_hb,_hz,_hD,hpos⟩ := actual_corrector_exists
  refine ⟨g,hg,hL2,hg0,hP,actual_chain_row_zero g hg hL2 hP,
    actual_path_increment_memLp g hg hL2,?_⟩
  intro n
  rw [actual_path_square_integral g hg n]
  exact hpos

end WP.V5.Brownian.BC.StationaryPath
