import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAnnulusRange

/-! The literal range of a marked projection is covered by the plane. -/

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

variable (G) in
theorem reference_cover (E : CompleteSurface G.val ≃ₜ M) :
    IsCoveringMap (Set.rangeFactorization (E ∘ referenceProjection G)) := by
  let f := E ∘ oldPoint Δ₀
  have hf : Topology.IsEmbedding f :=
    E.isEmbedding.comp (oldPoint_isOpenEmbedding Δ₀).isEmbedding
  have hr : range f = range (E ∘ referenceProjection G) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Δ₀ x
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨π₀ z, rfl⟩
  let k := hf.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he : k ∘ π₀ = Set.rangeFactorization (E ∘ referenceProjection G) := by
    funext z
    exact Subtype.ext rfl
  rw [← he]
  exact (OrbitSurface.projection_isCoveringMap Δ₀).homeomorph_comp k

end Physical.Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
