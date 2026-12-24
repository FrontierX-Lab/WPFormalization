import Papers.WP.Proof.RandomGeometry.V5BCNative.FixedStartMartingale.Moments
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional expectation from the SAME actual IT finite-history kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Preorder
open scoped ProbabilityTheory
namespace WP.V5.Brownian.BC.FixedStartMartingale
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep
open StationaryConditionalMean ActualPoissonAdapter StationaryPath StationaryMartingale FixedStartTail

/-- True martingale-difference conditional expectation for the entire history,
not merely its last angle or an asserted Markov/source result field. -/
theorem actual_post_first_increment_condExp_zero (θ : SpineType) (g : SpineType → ℝ) (hg : Measurable g)
    (hL2 : MemLp g 2 actualStationaryMeasure)
    (hP : ∀ᵐ θ ∂actualStationaryMeasure,
      g θ-(∫ a, g a ∂actualSpineKernel θ)=conditionalMean θ) (n : ℕ) :
    (postFirstRawLaw θ)[pathIncrement g n | historyFiltration n]=ᵐ[(postFirstRawLaw θ)] 0 := by
  let F : (Finset.Iic n → SpineStep)×SpineStep → ℝ :=
    fun p => chainIncrement g (p.1 ⟨n,by simp⟩,p.2)
  have hF : StronglyMeasurable F :=
    ((measurable_chainIncrement g hg).comp
      (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)).stronglyMeasurable
  have hint : Integrable (fun ω : Trajectory => F (frestrictLe n ω,ω (n+1))) (postFirstRawLaw θ) :=
    (actual_post_first_increment_memLp θ g hg hL2 n).integrable (by norm_num)
  have hc := condExp_prod_ae_eq_integral_condDistrib
    (measurable_frestrictLe n) (measurable_pi_apply (n+1)).aemeasurable hF hint
  have hk : condDistrib (fun ω : Trajectory => ω (n+1)) (frestrictLe n) (postFirstRawLaw θ)
      =ᵐ[(postFirstRawLaw θ).map (frestrictLe n)] SourceConstruction.historyKernel n := by
    have h := Kernel.condDistrib_trajMeasure (X:=fun _ : ℕ => SpineStep) (μ₀:=WP.V5.Brownian.TerminalDictionary.actualStepKernel ∘ₘ actualSpineKernel θ)
      (κ:=SourceConstruction.historyKernel) (a:=n)
    simpa only [postFirstRawLaw_eq_checked,checkedTrajectoryLaw_eq] using h
  have hkw := ae_of_ae_map (measurable_frestrictLe n).aemeasurable hk
  have hzw := actual_post_first_row_zero θ g hg hL2 hP n
  rw [historyFiltration_eq]
  filter_upwards [hc,hkw,hzw] with ω hcω hkω hzω
  calc
    _ = ∫ t, F (frestrictLe n ω,t) ∂condDistrib
        (fun ω : Trajectory => ω (n+1)) (frestrictLe n) (postFirstRawLaw θ) (frestrictLe n ω) := hcω
    _ = ∫ t, chainIncrement g (ω n,t) ∂fullStepKernel (ω n) := by
      rw [hkω]
      rfl
    _ = 0 := hzω.2

end WP.V5.Brownian.BC.FixedStartMartingale
