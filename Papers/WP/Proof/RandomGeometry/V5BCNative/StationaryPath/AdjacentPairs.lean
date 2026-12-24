import Papers.WP.Proof.RandomGeometry.V5BCNative.StationaryPath.Marginals
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Exact two-consecutive-full-state law of the actual stationary trajectory. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Preorder
open scoped ENNReal
namespace WP.V5.Brownian.BC.StationaryPath
open Common SpineKernel StationaryLabelPair StationaryNoncoboundary StationaryFullStep

def stationaryAdjacentLaw : Measure (SpineStep×SpineStep) :=
  stationaryStepLaw ⊗ₘ fullStepKernel

lemma actual_adjacent_lintegral (n : ℕ) (f : SpineStep×SpineStep → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (ω n,ω (n+1)) ∂stationaryRawLaw)=
      ∫⁻ s, ∫⁻ t, f (s,t) ∂fullStepKernel s ∂stationaryStepLaw := by
  let := stationaryStepLaw_probability
  let last : (Finset.Iic n → SpineStep) → SpineStep := fun p => p ⟨n,by simp⟩
  have hm : Measurable last := measurable_pi_apply _
  let F : (Finset.Iic n → SpineStep)×SpineStep → ℝ≥0∞ := fun p => f (last p.1,p.2)
  have hF : Measurable F := hf.comp ((hm.comp measurable_fst).prodMk measurable_snd)
  have hp : Measurable (fun ω : Trajectory => (frestrictLe n ω,ω (n+1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n+1))
  have ht : stationaryRawLaw.map (frestrictLe n) ⊗ₘ SourceConstruction.historyKernel n =
      stationaryRawLaw.map (fun ω => (frestrictLe n ω,ω (n+1))) := by
    rw [stationaryRawLaw,checkedTrajectoryLaw_eq]
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  have hl : (stationaryRawLaw.map (frestrictLe n)).map last=stationaryStepLaw := by
    rw [Measure.map_map hm (measurable_frestrictLe n)]
    exact actual_stationary_full_step_marginal n
  have hg : Measurable (fun s => ∫⁻ t, f (s,t) ∂fullStepKernel s) :=
    hf.lintegral_kernel_prod_right'
  calc
    _ = ∫⁻ q, F q ∂stationaryRawLaw.map (fun ω => (frestrictLe n ω,ω (n+1))) :=
      (lintegral_map hF hp).symm
    _ = ∫⁻ q, F q ∂(stationaryRawLaw.map (frestrictLe n) ⊗ₘ SourceConstruction.historyKernel n) := by rw [ht]
    _ = ∫⁻ p, ∫⁻ t, F (p,t) ∂SourceConstruction.historyKernel n p
        ∂stationaryRawLaw.map (frestrictLe n) := Measure.lintegral_compProd hF
    _ = ∫⁻ p, ∫⁻ t, f (last p,t) ∂fullStepKernel (last p)
        ∂stationaryRawLaw.map (frestrictLe n) := by
      apply lintegral_congr
      intro p
      rfl
    _ = ∫⁻ s, ∫⁻ t, f (s,t) ∂fullStepKernel s
        ∂(stationaryRawLaw.map (frestrictLe n)).map last := (lintegral_map hg hm).symm
    _ = _ := by rw [hl]

theorem actual_stationary_adjacent_pair (n : ℕ) :
    stationaryRawLaw.map (fun ω => (ω n,ω (n+1)))=stationaryAdjacentLaw := by
  let := stationaryStepLaw_probability
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf ((measurable_pi_apply n).prodMk (measurable_pi_apply (n+1)))]
  exact (actual_adjacent_lintegral n f hf).trans (Measure.lintegral_compProd hf).symm

end WP.V5.Brownian.BC.StationaryPath
