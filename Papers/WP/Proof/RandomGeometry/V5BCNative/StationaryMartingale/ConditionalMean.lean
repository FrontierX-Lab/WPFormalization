import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryMartingale.History
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional expectation from the SAME actual IT finite-history kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Preorder
open scoped ProbabilityTheory
namespace WP.V5.Brownian.BC.StationaryMartingale
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
open StationaryConditionalMean ActualPoissonAdapter StationaryPath

/-- True martingale-difference conditional expectation for the entire history,
not merely its last angle or an asserted Markov/source result field. -/
theorem actual_increment_condExp_zero (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure)
    (hP : ∀ᵐ θ ∂actualStationaryMeasure,
      g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) (n : ℕ) :
    stationaryRawLaw[pathIncrement g n | historyFiltration n]=ᵐ[stationaryRawLaw] 0 := by
  let F : (Finset.Iic n → SpineStep)×SpineStep → ℝ :=
    fun p => chainIncrement g (p.1 ⟨n,by simp⟩,p.2)
  have hF : StronglyMeasurable F :=
    ((measurable_chainIncrement g hg).comp
      (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hint : Integrable (fun ω : Trajectory => F (frestrictLe n ω,ω (n+1))) stationaryRawLaw :=
    (actual_path_increment_memLp g hg hL2 n).integrable (by norm_num)
  have hc := condExp_prod_ae_eq_integral_condDistrib
    (measurable_frestrictLe n) (measurable_pi_apply (n+1)).aemeasurable hF hint
  have hk : condDistrib (fun ω : Trajectory => ω (n+1)) (frestrictLe n) stationaryRawLaw
      =ᵐ[stationaryRawLaw.map (frestrictLe n)] SourceConstruction.historyKernel n := by
    let := stationaryStepLaw_probability
    have h := Kernel.condDistrib_trajMeasure (X:=fun _ : ℕ => SpineStep) (μ₀:=stationaryStepLaw)
      (κ:=SourceConstruction.historyKernel) (a:=n)
    simpa only [stationaryRawLaw,checkedTrajectoryLaw_eq] using h
  have hkw := ae_of_ae_map (measurable_frestrictLe n).aemeasurable hk
  have hz := actual_chain_row_zero g hg hL2 hP
  rw [←actual_stationary_full_step_marginal n] at hz
  have hzw := ae_of_ae_map (measurable_pi_apply n).aemeasurable hz
  rw [historyFiltration_eq]
  filter_upwards [hc,hkw,hzw] with ω hcω hkω hzω
  calc
    _ = ∫ t, F (frestrictLe n ω,t) ∂condDistrib
        (fun ω : Trajectory => ω (n+1)) (frestrictLe n) stationaryRawLaw (frestrictLe n ω) := hcω
    _ = ∫ t, chainIncrement g (ω n,t) ∂fullStepKernel (ω n) := by
      rw [hkω]
      rfl
    _ = 0 := hzω.2

end WP.V5.Brownian.BC.StationaryMartingale
