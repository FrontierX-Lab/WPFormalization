import Papers.WP.Proof.Spectral.Classical.PantsCyclicTopology
import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants

/-! Full small-spectrum dimension bound on the original complete pants quotient. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Spectral.Classical
open Set WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Task2.CriticalMoving

set_option warningAsError false in
/-- The actual complete pants Laplacian has at most one eigenvalue at or
below one quarter, counted with its full complex multiplicity. -/
theorem pants_small_spectrum_bound :
    ∀ (Gamma : SurfaceGroup) (l : SL2Lift Gamma.val.group)
      (hd : DiscreteTopology l.group) (hf : IsCancelSMul l.group ℍ),
      let := hd
      let := hf
      ∀ hGraph : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group),
        Nonempty (OrbitSurface Gamma ≃ₜ PantsInterior) →
        PartialSpectral.extendedDimension
          (⨆ lam : {r : ℝ // r≤1/4},
            PartialSpectral.eigenspace (ActualOperator.laplacian l.group hGraph) lam.val)≤1 := by
  intro Gamma l hd hf
  dsimp only
  intro hGraph hPants
  obtain ⟨e⟩ := hPants
  exact pants_small_spectrum_bound_of_cyclic_deck_separation Gamma l hd hf hGraph ⟨e⟩
    (actual_pants_cyclicDeckSeparation l.group
      ((WP.V5.Task2.CriticalMoving.Joint.liftHomeomorph Gamma l).trans e))

end WP.V5.Spectral.Classical
