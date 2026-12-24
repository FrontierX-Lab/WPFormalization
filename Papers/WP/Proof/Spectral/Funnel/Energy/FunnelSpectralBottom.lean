import Papers.WP.Proof.Spectral.Funnel.Energy.ModelEnergyRange
import Papers.WP.Proof.Spectral.Classical.HyperbolicSpectralBottom

/-! OWN composition: the SAME actual old funnel operator's spectral bottom
is its literal model energy. The generic independent classical input and
Soares are used as theorems, never as a new beta or law-valid source field. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

theorem actual_funnel_spectral_bottom (F : ActualFunnelFamily) (s : Waist) :
    actualFunnelEnergy F s=modelEnergy s.val := by
  let := F.discrete s
  let := F.free s
  have h := WP.V5.Spectral.Classical.patterson_sullivan_spectral_bottom
    (sourceParabolicAtWaist s.val s.property) (literalWaistLift s)
    (F.discrete s) (F.free s) (F.graph s)
  have hw := source_waist_parameter_gt_two s.val s.property
  have hd := (hecke_exponent_estimates.2.2.2.1 _ hw).1
  rw [actual_waist_surface_exponent,ite_eq_right (not_le_of_gt hd)] at h
  exact h

theorem actual_funnel_energy_bounds (F : ActualFunnelFamily) (s : Waist) :
    0<actualFunnelEnergy F s ∧ actualFunnelEnergy F s<1/4 := by
  rw [actual_funnel_spectral_bottom]
  exact actual_model_energy_range s

/-- The old deficit is the actual operator-bottom deficit at the physical
waist, rather than a function assigned to have the requested statistics. -/
theorem actual_funnel_deficit (F : ActualFunnelFamily) (s : Waist) :
    heckeDeficit (2*Real.cosh (s.val/4))=1/4-actualFunnelEnergy F s := by
  rw [actual_funnel_spectral_bottom]
  change (heckeExponent (2*Real.cosh (s.val/4))-1/2)^2=
    1/4-heckeExponent (2*Real.cosh (s.val/4))*(1-heckeExponent (2*Real.cosh (s.val/4)))
  ring

/-- An inhabitant of the EXISTING exact target, not an additional assumption
of that target. The normal actual graph certificate remains explicit. -/
theorem actual_funnel_energy_identification (F : ActualFunnelFamily) :
    FunnelEnergyIdentificationTarget F := fun s=>actual_funnel_spectral_bottom F s

end WP.V5.Spectral.FunnelEnergyProof
