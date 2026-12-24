import Papers.WP.Proof.Spectral.Huang.CuspSpectralParameterEndpoint.Diagonal
import Papers.WP.Proof.Probability.V5RadonVague

/-! The endpoint is in the project's actual Cc-induced vague topology,
with the original nonnegative normalized Radon measures. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u v w
namespace WP.V5.Spectral.CuspEndpoint
open WP WP.External WP.V5.Task2.CriticalMoving CriticalCountProof CriticalMeanProof
open PositiveDensityLimit PhysicalEnergy PhysicalFamily CuspDominated
open MeasureTheory Set Filter
open scoped _root_.Topology CompactlySupported NNReal
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (S : SpectralGeometry H)

/-- The n-scale diagonal gives the lambda endpoint for every original Cc
test. These hypotheses are proved output properties, not normal source fields. -/
theorem cusp_Cc_endpoint
    (nu : PositiveDensity → Measure ActualOperator.LowEnergy)
    (hnu : PhysicalFamilyProperty S nu) (nuInf : Measure ActualOperator.LowEnergy)
    (hInf : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      CuspPhysicalLimitAt S gs ns nuInf)
    (F : C_c(ActualOperator.LowEnergy, ℝ)) :
    Tendsto (fun lam : PositiveDensity => (∫ e, F e ∂nu lam) / lam.val)
      atTop (𝓝 (∫ e, F e ∂nuInf)) := by
  let : (atTop : Filter PositiveDensity).IsCountablyGenerated := by
    change (atTop : Filter (Ioi (0 : ℝ))).IsCountablyGenerated
    rw [atTop_Ioi_eq]
    infer_instance
  apply tendsto_of_seq_tendsto
  intro ls hl
  exact family_cusp_endpoint_by_diagonal S nu hnu nuInf hInf ls
    (tendsto_Ioi_atTop.mp hl) F

/-- Literal nu_lambda/lambda tends vaguely to the SAME actual cusp-limit
measure; the nonnegative inverse scale is in the original Radon carrier. -/
theorem cusp_vague_endpoint
    (nu : PositiveDensity → Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hnu : PhysicalFamilyProperty S (fun lam => (nu lam).toMeasure))
    (nuInf : Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy)
    (hInf : ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop →
      CuspPhysicalLimitAt S gs ns nuInf.toMeasure) :
    Tendsto (fun lam : PositiveDensity =>
      Probability.LocallyFiniteRadonMeasure.scale ActualOperator.LowEnergy
        (NNReal.mk ((lam.val)⁻¹) (inv_nonneg.mpr lam.property.le)) (nu lam)) atTop (𝓝 nuInf) := by
  apply (_root_.Topology.IsInducing.induced
    (fun mu : Probability.LocallyFiniteRadonMeasure ActualOperator.LowEnergy =>
      fun F : C_c(ActualOperator.LowEnergy, ℝ) => ∫ e, F e ∂mu.toMeasure)).tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro F
  have he (lam : PositiveDensity) :
      (∫ e, F e ∂(Probability.LocallyFiniteRadonMeasure.scale ActualOperator.LowEnergy
        (NNReal.mk ((lam.val)⁻¹) (inv_nonneg.mpr lam.property.le)) (nu lam)).toMeasure) =
      (∫ e, F e ∂(nu lam).toMeasure) / lam.val := by
    change (∫ e, F e ∂(((NNReal.mk ((lam.val)⁻¹) (inv_nonneg.mpr lam.property.le)) : ℝ≥0) •
      (nu lam).toMeasure)) = _
    rw [integral_smul_nnreal_measure]
    simp only [NNReal.smul_def, NNReal.coe_mk, div_eq_mul_inv]
    ring
  simpa only [Function.comp_def, he] using cusp_Cc_endpoint S (fun lam => (nu lam).toMeasure) hnu
    nuInf.toMeasure hInf F

end WP.V5.Spectral.CuspEndpoint
