import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMartingale.ConditionalMean

/-! The actual corrected partial sums are a genuine history martingale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace WP.V5.Brownian.BC.StationaryMartingale
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryPath
open StationaryConditionalMean ActualPoissonAdapter

def martingaleSum (g : SpineType → ℝ) (n : ℕ) (ω : Trajectory) : ℝ :=
  ∑ i ∈ Finset.range n, pathIncrement g i ω

lemma martingaleSum_succ_sub (g : SpineType → ℝ) (n : ℕ) :
    martingaleSum g (n+1)-martingaleSum g n=pathIncrement g n := by
  funext ω
  simp only [Pi.sub_apply,martingaleSum,Finset.sum_range_succ]
  ring

lemma martingaleSum_stronglyAdapted (g : SpineType → ℝ) (hg : Measurable g) :
    StronglyAdapted historyFiltration (martingaleSum g) := by
  intro n
  exact Finset.stronglyMeasurable_fun_sum (Finset.range n) (fun i hi =>
    (measurable_pathIncrement_history g hg n i (Finset.mem_range.mp hi)).stronglyMeasurable)

lemma martingaleSum_integrable (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure) (n : ℕ) :
    Integrable (martingaleSum g n) stationaryRawLaw := by
  exact integrable_finsetSum (Finset.range n) (fun i _ =>
    (actual_path_increment_memLp g hg hL2 i).integrable (by norm_num))

theorem actual_corrected_partial_sums_martingale (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure)
    (hP : ∀ᵐ θ ∂actualStationaryMeasure,
      g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) :
    Martingale (martingaleSum g) historyFiltration stationaryRawLaw := by
  apply martingale_of_condExp_sub_eq_zero_nat (martingaleSum_stronglyAdapted g hg)
    (martingaleSum_integrable g hg hL2)
  intro n
  rw [martingaleSum_succ_sub]
  exact actual_increment_condExp_zero g hg hL2 hP n

/-- No actual Poisson-solution or martingale conclusion is a new premise. -/
theorem actual_stationary_martingale_exists :
    ∃ g : SpineType → ℝ, Measurable g ∧ MemLp g 2 actualStationaryMeasure ∧
      Martingale (martingaleSum g) historyFiltration stationaryRawLaw ∧
      (∀ n : ℕ, MemLp (pathIncrement g n) 2 stationaryRawLaw) ∧
      (∀ n : ℕ, 0 < ∫ ω, (pathIncrement g n ω)^2 ∂stationaryRawLaw) := by
  obtain ⟨g,hg,hL2,_h0,hP,_hr,hDs,hpos⟩ := actual_stationary_corrector_inputs
  exact ⟨g,hg,hL2,actual_corrected_partial_sums_martingale g hg hL2 hP,hDs,hpos⟩

end WP.V5.Brownian.BC.StationaryMartingale
