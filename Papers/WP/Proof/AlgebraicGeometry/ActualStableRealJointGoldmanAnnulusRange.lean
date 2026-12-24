import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusCommon

/-! Ordinary image of the marked projection inside the filled surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling.Developing

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel

local notation "SL₂" => SL(2, ℝ)
local notation "i₀" => UpperHalfPlane.I
local notation "Disk" => Metric.ball (0 : ℂ) 1
variable (S T : SL(2, ℝ)) (F₀ F : ℍ ≃ₜ ℍ) {b : ℍ}

open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Local.BorderedSource WP.V5.Spectral.ParabolicPairProof

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open scoped Real
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.Joint
variable {M : Type} [TopologicalSpace M] {n : ℕ} {G : CofiniteSurfaceGroup}
    (P : PeripheralSystem G.val n)
local notation "L₀" => classicalLift (Deck G.val) (And.right (Subtype.property G.val))
local notation "Δ₀" => linearGroup G.val
local notation "π₀" => OrbitSurface.projection Δ₀

theorem reference_range (E : CompleteSurface G.val ≃ₜ M) (y : M) :
    (∀ i, y ≠ E (referenceCentre P i)) ↔ y ∈ range (E ∘ referenceProjection G) := by
  obtain ⟨x, rfl⟩ := E.surjective y
  constructor
  · intro h
    cases x with
    | inl x =>
      obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective Δ₀ x
      exact ⟨w, rfl⟩
    | inr c =>
      let : DiscreteTopology (L₀).group := discreteLinear G.val
      let : IsCancelSMul (L₀).group ℍ := freeLinear G.val
      obtain ⟨i, rfl⟩ := (peripheralCuspClassEquiv G.val L₀ P).surjective c
      exact (h i rfl).elim
  · rintro ⟨z, hz⟩ i hi
    exact Sum.inl_ne_inr (E.injective (hz.trans hi))

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
