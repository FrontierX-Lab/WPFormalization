import Papers.WP.Proof.Spectral.ModelSpectrum.ActualFunnelGroundState
import Papers.WP.Proof.Spectral.Funnel.NativeActualCore.NativeSourceSurjectivity
import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsSourcePoint

/-! ALL positive physical waists in the SAME actual source. The original
empty FN coordinate supplies a genuine actual marked representative; no
extra model-existence, eigenvalue or statistical result field is assumed. -/
noncomputable section
set_option autoImplicit false
universe u v w
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Spectral.NativeActualCoreProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open MeasureTheory

variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc} {W0 : ClassicalWPSource B0}

theorem source_all_funnel_spectra (D : ClassicalBorderedSlices W0) (F : ActualFunnelFamily)
    (hs : WP.Stable 0 3) :
    ∀ s : Waist,
      let := F.discrete s
      let := F.free s
      let Op := ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)
      actualFunnelEnergy F s=modelEnergy s.val ∧
      (0<actualFunnelEnergy F s ∧ actualFunnelEnergy F s<1/4) ∧
      PartialSpectral.IsEigenvalue Op (actualFunnelEnergy F s) ∧
      PartialSpectral.multiplicity Op (actualFunnelEnergy F s)=1 ∧
      (∀ lam : ℝ,lam≤1/4→(PartialSpectral.IsEigenvalue Op lam ↔lam=actualFunnelEnergy F s)) ∧
      PartialSpectral.positiveSubquarterMeasure Op=Measure.dirac (actualFunnelEnergy F s) := by
  intro s
  let x : Fin 1→ℝ := fun _=>s.val
  have hx : ∀ i,0<x i := fun _=>s.property
  let T := W0.typeData 0 3 hs
  let X := PantsDiracProof.pantsPoint (D.typeSource 0 3 hs) (carrierBoundaryLengths 2 x)
    (carrier_lengths_nonnegative 2 x hx)
  obtain ⟨rho,_hρ⟩ := nativeSourcePoint_surjective D 0 2 1 hs x hx X
  refine ⟨actual_funnel_spectral_bottom F s,actual_funnel_energy_bounds F s,
    actual_funnel_ground_eigenvalue F T.reference T.referencePeripheral T.pants x hx rho,
    actual_funnel_ground_multiplicity F T.reference T.referencePeripheral T.pants x hx rho,
    ?_,actual_funnel_positive_subquarter_measure F T.reference T.referencePeripheral T.pants x hx rho⟩
  intro lam hlam
  exact actual_funnel_small_eigenvalue_iff F T.reference T.referencePeripheral T.pants x hx rho lam hlam

end WP.V5.Spectral.FunnelSmallSpectrumProof
