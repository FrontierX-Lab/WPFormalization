import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFilledCompact
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberPositiveCusp

/-! Every actual marked zero-boundary sphere becomes a plane after deleting any point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualCuspCountProof
open WP.Topology WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open LeanEval.Topology.ClassificationOfSurfaces (SphereRepresentative)

variable {n : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
    (D : ReferencePants R P 0) (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "G₀" => BorderedWP.markedImage ρ
local notation "Δ₀" => linearGroup G₀

include D in
theorem filled_sphere (hn : 0 < n) :
    Nonempty (CompleteSurface G₀ ≃ₜ SphereRepresentative) := by
  let m := completeMarking ρ
  let Γ : CofiniteSurfaceGroup := ⟨G₀, m.property.cofinite⟩
  let l := classicalLift (Deck R.val) R.val.property.2
  let k := classicalLift (Deck G₀) (G₀).property.2
  let : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let : DiscreteTopology k.group := discreteLinear G₀
  let : IsCancelSMul k.group ℍ := freeLinear G₀
  have hRef := actual_reference_native_finite_area R l
  have hImg := actual_reference_native_finite_area Γ k
  obtain ⟨G, _, hG⟩ := m.property.marking
  let E := l.equivalence.trans ((markedImageDeckEquiv m).trans k.equivalence.symm)
  have hE (a : l.group) (z : ℍ) : G (a • z) = E a • G z := by
    change G ((a : SL(2, ℝ)) • z) = (E a : SL(2, ℝ)) • G z
    rw [← lift_action (Deck R.val) l a, hG, ← lift_action (Deck Γ.val) k (E a)]
    have he : k.equivalence (E a) = markedImageDeckEquiv m (l.equivalence a) :=
      k.equivalence.apply_symm_apply _
    rw [he]
    rfl
  let H := originalSLOrbitHomeomorph l.group k.group G E hE
  have hEuler : RationalActualCoreEuler.orbitEuler l.group hRef =
      RationalActualCoreEuler.orbitEuler k.group hImg := by
    unfold RationalActualCoreEuler.orbitEuler
    rw [RationalHomology.finrank_eq_of_homotopyEquiv H.toHomotopyEquiv 0,
      RationalHomology.finrank_eq_of_homotopyEquiv H.toHomotopyEquiv 1,
      RationalHomology.finrank_eq_of_homotopyEquiv H.toHomotopyEquiv 2]
  have hGeo := actual_reference_geometricGenus R l hRef P D
  have hC₀ : cuspNumber l.group = n := actual_cuspClass_card R.val l P
  have hC₁ : cuspNumber k.group = n := actual_cuspClass_card Γ.val k (markedImagePeripheral m)
  rw [geometric_euler, geometric_euler, hGeo, hC₀, hC₁] at hEuler
  have hg : geometricGenus k.group hImg = 0 := by omega
  obtain ⟨e, _⟩ := actual_positive_cusp_genus_zero_filled_sphere k.group hImg hg (n-1)
    (by omega)
  exact ⟨e⟩

def punctured {M : Type} [TopologicalSpace M] [T1Space M] (p : M) :
    TopologicalSpace.Opens M := ⟨{p}ᶜ, isOpen_compl_singleton⟩

include D in
theorem punctured_plane (hn : 0 < n) (p : CompleteSurface G₀) :
    Nonempty (punctured p ≃ₜ ℂ) := by
  obtain ⟨F⟩ := filled_sphere D ρ hn
  let J : punctured p ≃ₜ ({F p}ᶜ : Set SphereRepresentative) :=
    F.subtype (fun z => by
      change z ≠ p ↔ F z ≠ F p
      exact (not_congr (show F z = F p ↔ z = p from F.injective.eq_iff)).symm)
  exact ⟨J.trans (WP.V5.BoundaryRelabelProposal.sphereComplementPlane (F p))⟩

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
