import Papers.WP.Proof.Spectral.Classical.PantsSmallSpectrum
import Papers.WP.Proof.Spectral.Funnel.MarkedTopology.LiteralFunnelTopology
import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift

/-! OWN application of the generic BMM bound to the LITERAL original
funnel operator. The required complete three-ended topology is PROVED. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Spectral WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.MarkedTopologyProof WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.Next

lemma literal_source_pants_topology (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    Nonempty (OrbitSurface (sourceParabolicAtWaist (x 0) (hx 0)) ≃ₜ PantsInterior) := by
  obtain ⟨e⟩ := literal_funnel_three_ended R P pants x hx rho
  exact ⟨(WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph
    (sourceParabolicAtWaist (x 0) (hx 0)) (literalWaistLift ⟨x 0,hx 0⟩)).symm.trans e⟩

/-- All real eigenvalues at <=quarter and FULL multiplicities; zero is not
silently removed. No dimension or desired spectral statement is a premise. -/
theorem actual_funnel_small_spectrum_bound (F : ActualFunnelFamily)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x)) :
    let s : Waist := ⟨x 0,hx 0⟩
    let := F.discrete s
    let := F.free s
    PartialSpectral.extendedDimension
      (⨆ lam : {r : ℝ // r≤1/4}, PartialSpectral.eigenspace
        (ActualOperator.laplacian (actualFunnelGroup s) (F.graph s)) lam.val)≤1 := by
  let s : Waist := ⟨x 0,hx 0⟩
  exact WP.V5.Spectral.Classical.pants_small_spectrum_bound
    (sourceParabolicAtWaist (x 0) (hx 0)) (literalWaistLift s)
    (F.discrete s) (F.free s) (F.graph s) (literal_source_pants_topology R P pants x hx rho)

end WP.V5.Spectral.FunnelSmallSpectrumProof
