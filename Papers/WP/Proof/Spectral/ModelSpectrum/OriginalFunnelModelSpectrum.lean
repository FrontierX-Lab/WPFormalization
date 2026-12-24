import Papers.WP.Proof.Spectral.ModelSpectrum.FunnelModelComplete
import Papers.WP.Proof.Spectral.Funnel.LongWaist

/-! The source spectral statement on the canonical complete funnel
family and its literal closed operator. -/

noncomputable section
set_option autoImplicit false
universe u v w
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.FunnelSpectrumComplete

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.HeckePoincareProof
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelLongWaist
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open MeasureTheory

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {W : ClassicalWPSource B}

/-- The critical exponent and spectral bottom on the literal complete
surface require no marked WP family or model carrier as a caller input. -/
theorem original_literal_funnel_exponent_and_bottom (s : Waist) :
    let δ := surfaceCriticalExponent (sourceParabolicAtWaist s.val s.property)
    let β := actualFunnelEnergy literalFunnelFamily s
    (1/2 < δ ∧ δ < 1) ∧ β = δ*(1-δ) ∧ (0 < β ∧ β < 1/4) := by
  dsimp only
  rw [actual_waist_surface_exponent,actual_funnel_spectral_bottom]
  exact ⟨hecke_exponent_estimates.2.2.2.1 _ (source_waist_parameter_gt_two s.val s.property),
    rfl,actual_model_energy_range s⟩

/-- The actual exponent, bottom and unique small eigenvalue in §15,
with the discrete group, free action and closed graph produced internally. -/
theorem original_literal_funnel_exponent_and_ground (D : ClassicalBorderedSlices W)
    (s : Waist) :
    let F := literalFunnelFamily
    let := F.discrete s
    let := F.free s
    let op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
    let δ := surfaceCriticalExponent (sourceParabolicAtWaist s.val s.property)
    let β := actualFunnelEnergy F s
    (1/2 < δ ∧ δ < 1) ∧ β = δ*(1-δ) ∧ (0 < β ∧ β < 1/4) ∧
      PartialSpectral.IsEigenvalue op β ∧ PartialSpectral.multiplicity op β = 1 ∧
      (∀ t : ℝ, t ≤ 1/4 → (PartialSpectral.IsEigenvalue op t ↔ t = β)) ∧
      PartialSpectral.positiveSubquarterMeasure op = Measure.dirac β := by
  have hs : WP.Stable 0 3 := by decide
  obtain ⟨hδ,hFormula,hβ⟩ := original_literal_funnel_exponent_and_bottom s
  obtain ⟨_,_,hEig,hMult,hUnique,hMeasure⟩ :=
    WP.V5.Spectral.FunnelSmallSpectrumProof.source_all_funnel_spectra D literalFunnelFamily hs s
  exact ⟨hδ,hFormula,hβ,hEig,hMult,hUnique,hMeasure⟩

end WP.V5.Spectral.FunnelSpectrumComplete
