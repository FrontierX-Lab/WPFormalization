import Papers.WP.Proof.Local.AngularCutKernel

/-! Finite angular sums with a terminal correction and the literal first cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace WP.V5.Brownian.BC.StationaryLabelPair
open Common Common.Followup TerminalDictionary SpineKernel
open WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

open FixedCutProduct StationaryNoncoboundary
open RootCone SourceTail ProbabilityTheory

def extendReward (e : ℝ) (f : Trajectory → ℝ) (p : SpineStep × Trajectory) : ℝ :=
  angularStep e p.1 + keepBeforeHalf f (nextAngle p.1) p.2

def truncatedReward (e : ℝ) : ℕ → Trajectory → ℝ
  | 0, ω => compensatedStep e (ω 0)
  | n+1, ω => extendReward e (truncatedReward e n) (ω 0,shiftTrajectory ω)

theorem measurable_extendReward {e : ℝ} (he : 0 < e) {f : Trajectory → ℝ}
    (hf : Measurable f) : Measurable (extendReward e f) :=
  ((measurable_angularStep he).comp measurable_fst).add ((measurable_keepBeforeHalf hf).comp
    ((measurable_nextAngle.comp measurable_fst).prodMk measurable_snd))

theorem measurable_truncatedReward {e : ℝ} (he : 0 < e) (n : ℕ) :
    Measurable (truncatedReward e n) := by
  induction n with
  | zero => exact (measurable_compensatedStep he).comp (measurable_pi_apply 0)
  | succ n ih =>
    exact (measurable_extendReward he ih).comp
      ((measurable_pi_apply 0).prodMk measurable_shiftTrajectory)

theorem truncatedReward_bound {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ ω, |truncatedReward e n ω| ≤ (n+1 : ℝ)*C := by
  obtain ⟨C,hC,_,hr,hu⟩ := angular_potential_bounds he
  refine ⟨C,hC,?_⟩
  intro n
  induction n with
  | zero =>
    intro ω
    simpa only [truncatedReward,Nat.cast_zero,zero_add,one_mul] using hu (ω 0)
  | succ n ih =>
    intro ω
    rw [truncatedReward,extendReward]
    dsimp only
    apply (abs_add_le _ _).trans
    have hk : |keepBeforeHalf (truncatedReward e n) (nextAngle (ω 0)) (shiftTrajectory ω)| ≤
        (n+1 : ℝ)*C := by
      rcases keepBeforeHalf_cases (truncatedReward e n) (nextAngle (ω 0)) (shiftTrajectory ω)
        with hh | hh
      · rw [hh,abs_zero]
        positivity
      · rw [hh]
        exact ih _
    exact (add_le_add (hr _) hk).trans_eq (by push_cast; ring)

theorem truncatedReward_integrable {e : ℝ} (he : 0 < e) (n : ℕ) (μ : Measure Trajectory)
    [IsFiniteMeasure μ] :
    Integrable (truncatedReward e n) μ ∧ Integrable (fun ω => truncatedReward e n ω ^ 2) μ := by
  obtain ⟨C,_,hC⟩ := truncatedReward_bound he
  have hm := measurable_truncatedReward he n
  constructor
  · exact Integrable.of_bound hm.aestronglyMeasurable ((n+1 : ℝ)*C)
      (Eventually.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hC n ω))
  · apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable (((n+1 : ℝ)*C)^2)
    filter_upwards with ω
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC n ω) _

theorem source_first_real (S : SourceFamily) (x : SpineType)
    {g : SpineStep → ℝ} (hg : Measurable g)
    (hi : Integrable (fun ω : Trajectory => g (ω 0)) (sourceKernel S x)) :
    (∫ ω, g (ω 0) ∂sourceKernel S x) = ∫ s, g s ∂actualStepKernel x := by
  have h := source_split_real S x (g := fun p => g p.1) (hg.comp measurable_fst) hi
  simpa only [integral_const,probReal_univ,one_smul] using h

end WP.V5.Brownian.BC.StationaryLabelPair
