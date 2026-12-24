import Papers.WP.Proof.Geometry.CompactPhysicalCoreBoundary.Actual
import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses
import Papers.WP.Proof.Local.WeilPetersson.MarkedRepresentations
import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry

/-! Ordinary Dehn–Nielsen–Baer realization in actual deck coordinates.
This is an explicitly deferred input, with no axiom or admitted theorem. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Local.CoreMarking

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps

/-- An isomorphism from a cofinite surface deck group to a noncyclic
finitely generated Fuchsian group is induced by a positive plane
marking when it sends all peripheral classes to distinct actual
cusp or funnel ends, exhausts the ends, and agrees literally at one
retained parabolic. The last condition fixes the orientation sign.

The end conditions below express exhaustion by comparing the actual
number of cusp and physical convex-core boundary classes with the
complete peripheral labels of the cofinite source. The isomorphism
preserves primitiveness and unoriented conjugacy, so its end map
is injective. See Farb–Margalit, *A Primer on Mapping Class Groups*,
§8.2.7, Theorem 8.8, together with the ordinary finite-type
cusp/funnel classification and plane isotopy. -/
def ClassicalOrientedFiniteEndsMarking : Prop :=
  ∀ (R : CofiniteSurfaceGroup) {n : ℕ} (P : PeripheralSystem R.val n)
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (e : Deck R.val ≃* Deck Γ),
    Γ.val.group.FG → (¬IsCyclic Γ.val.group) →
    let C := CoreCover.coreDomain (Deck Γ)
    Nat.card (ParabolicCuspClass l.group) +
      Nat.card (ConnectedComponents (boundary l.group C)) = n →
    (∀ i, IsParabolicPSL (e (P.generator i) : PSL2) ∨
      (IsAxial (e (P.generator i) : PSL2) ∧
        axisSet (e (P.generator i) : PSL2) ⊆ frontier C)) →
    (∃ i, (e (P.generator i) : PSL2) = (P.generator i : PSL2)) →
    HasGeometricMarking R ⟨Γ.val.group.subtype.comp e.toMonoidHom⟩

end WP.V5.Local.CoreMarking
