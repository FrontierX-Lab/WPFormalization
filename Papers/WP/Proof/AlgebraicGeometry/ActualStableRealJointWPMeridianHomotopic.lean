import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMeridianEquivariant

/-! Developing markings related by a homotopy in the ordinary locus give the same marked class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 4)
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val
local notation "Root" => referenceCentre P (Fin.last 3)
local notation "Base" => Physical.Holonomy.Goldman.Periods.Filling.punctured (Root)

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods
variable [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
local notation "Raw" => MarkedRepresentation P 0


theorem homotopic (E' : CompleteSurface R.val ≃ₜ M) (u v : Raw)
    (hu : Developed P E u) (hv : Developed P E' v)
    (h : ∀ i, E (referenceCentre P i) = E' (referenceCentre P i))
    (B : I × ℍ → M) (hc : Continuous B)
    (h0 : ∀ z, B (0, z) = E (referenceProjection R z))
    (h1 : ∀ z, B (1, z) = E' (referenceProjection R z))
    (hd : ∀ t (w : Word) z, B (t, (w : PSL2) • z) = B (t, z))
    (ha : ∀ t z i, B (t, z) ≠ E (referenceCentre P i)) :
    toMarkedClass u = toMarkedClass v := by
  obtain ⟨F, hf, hs⟩ := endpoint_equivariant P E B hc h0 hd ha
  have he (z) := (hf z).trans (h1 z)
  obtain ⟨l, hl⟩ := endpoint_inverse P E E' h F he
  obtain ⟨k, hk⟩ := word P E E' u v hu hv l (fun z => by rw [hl]; exact he z)
  apply Quot.sound
  refine ⟨k⁻¹, fun w => ?_⟩
  rw [inv_inv]
  exact hk w w (fun z => by rw [hl, hl, hs])

end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
