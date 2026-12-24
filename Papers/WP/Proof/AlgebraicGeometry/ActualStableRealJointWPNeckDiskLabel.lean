import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskMeridian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurn
import Papers.WP.Proof.Local.BorderedSource.ReferenceMarkingPeripheralGerms

/-! A twist supported off the centres induces an honest labelled change of marking. -/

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


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

open WP.V5.Local.BorderedWP WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Holonomy.Goldman.Periods Reflection Filling.Developing.Mirror
open WP.Geometry.HyperbolicModel
local notation "π₀" => OrbitSurface.projection (Δ₀)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0

variable (J : M ≃ₜ M) (l : ℍ ≃ₜ ℍ)
    (hfinal : ∀ i, ⇑J =ᶠ[𝓝 (E (referenceCentre P i))] id)
    (hl : ∀ z, E (referenceProjection R (l z)) = J (E (referenceProjection R z)))


include hfinal hl
set_option maxHeartbeats 550000 in
-- Compare compactified and punctured quotient types for the same covering group.
theorem lift_label (i : Fin n) :
    ∃ (A : MulAut Word) (L : ℍ ≃ₜ ℍ),
      GeometricMarkingChange P A ∧ (∀ z, p (L z) = J (p z)) ∧
      ∀ (b : Word) z, L ((b : PSL2) • z) = (A b : PSL2) • L z := by
  let : DiscreteTopology (L₀).group := discreteLinear R.val
  let : IsCancelSMul (L₀).group ℍ := freeLinear R.val
  let q := E ∘ oldPoint (Δ₀)
  have hi : _root_.Topology.IsOpenEmbedding q :=
    E.isOpenEmbedding.comp (oldPoint_isOpenEmbedding (Δ₀))
  have hr : range q = range (p) := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Δ₀) a
      exact ⟨z,rfl⟩
    rintro ⟨z,rfl⟩
    exact ⟨π₀ z,rfl⟩
  have hv (z : M) : z ∈ range q ↔ J z ∈ range q := by
    rw [hr]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨l x,hl x⟩
    rintro ⟨x,hx⟩
    obtain ⟨t,rfl⟩ := l.surjective x
    exact ⟨t,J.injective ((hl t).symm.trans hx)⟩
  let b := hi.isEmbedding.toHomeomorph
  let h := b.trans ((J.subtype hv).trans b.symm)
  have hbh (z) : q (h z) = J (q z) :=
    congrArg Subtype.val (b.apply_symm_apply ((J.subtype hv) (b z)))
  have hEnd (t : Fin n) : ∃ U : Set (CompleteSurface R.val), IsOpen U ∧
      referenceCentre P t ∈ U ∧ ∀ z, oldPoint (Δ₀) z ∈ U → h z = z := by
    obtain ⟨U,hU,ho,hc⟩ := mem_nhds_iff.mp
      (E.continuous.continuousAt.eventually (hfinal t))
    exact ⟨U,ho,hc,fun z hz => hi.injective ((hbh z).trans (hU hz))⟩
  obtain ⟨U,hU,hc,HH⟩ := hEnd i
  obtain ⟨_,hu,⟨z,rfl⟩⟩ := mem_closure_iff_nhds.mp
    (denseRange_oldPoint (Δ₀) (referenceCentre P i)) _ (hU.mem_nhds hc)
  obtain ⟨x,rfl⟩ := OrbitSurface.projection_surjective (Δ₀) z
  have hx : ∀ᶠ y in 𝓝 (π₀ x), h y = y :=
    ((oldPoint_isOpenEmbedding (Δ₀)).continuous.continuousAt.eventually
      (hU.eventually_mem hu)).mono HH
  obtain ⟨A,L,hA,ho,hπ,he⟩ :=
    original_reference_geometric_marking_of_identity_germs P (L₀) h x hx hEnd
  exact ⟨A,L,⟨hA,L,ho,he⟩,fun z => (congrArg q (hπ z)).trans (hbh _),he⟩

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
