import Papers.WP.Proof.Geometry.ActualConvexDomainQuotientSurface
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-! Uninhabited SOURCE-REVIEW CANDIDATE. No theorem/axiom/instance is asserted.
All surfaces below are literal discrete free Fuchsian convex quotients.
There is no ambient source, RN, network, recording, length budget or statistic. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SubsurfaceCandidate
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration

/-- Physical frontier in the full orbit space, regarded as part of the
actual convex quotient. This is never the frontier of subtype `univ`. -/
def physicalBoundary (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) : Set (Space Γ C) :=
  Subtype.val ⁻¹' frontier (imageDomain Γ C)

def surfaceInterior (Γ : Subgroup SL(2, ℝ)) (C : Set ℍ) : Set (Space Γ C) :=
  Subtype.val ⁻¹' interior (imageDomain Γ C)

/-- The once-traversed actual circle supplied by a complete boundary
homeomorphism. Arbitrary degree maps or representative existence fields
are not substituted for these parametrizations. -/
def boundaryCircleLoop {X : Type} [TopologicalSpace X] {A : Set X} {k : ℕ}
    (e : (Fin k × LoopCircle) ≃ₜ A) (i : Fin k) : ClosedLoop X where
  map := ⟨fun t => (e (i, Quot.mk loopCircleEndpoint t)).val,
    continuous_subtype_val.comp (e.continuous.comp (continuous_const.prodMk continuous_quot_mk))⟩
  closed := by
    have he : (Quot.mk loopCircleEndpoint (0 : unitInterval) : LoopCircle) =
        Quot.mk loopCircleEndpoint (1 : unitInterval) := Quot.sound ⟨rfl, rfl⟩
    exact congrArg (fun z : LoopCircle => (e (i, z)).val) he

/-- Ordinary possible complement types, phrased only through actual
connected components. The half-open cylinder retains the original
surface's physical boundary; the open cylinder is a puncture/cusp side. -/
def OrdinaryComplementTypes {X : Type} [TopologicalSpace X] (U : Set X) : Prop :=
  ∀ x ∈ Uᶜ,
    Nonempty ((connectedComponentIn Uᶜ x) ≃ₜ (ℝ × ℝ)) ∨
    Nonempty ((connectedComponentIn Uᶜ x) ≃ₜ (LoopCircle × ℝ)) ∨
    Nonempty ((connectedComponentIn Uᶜ x) ≃ₜ (LoopCircle × Set.Ici (0 : ℝ)))

/-- Proposed independent ordinary surface-topology consequence. Pending
primary-scope review: this definition has NO inhabitant. It is not a
source of paper support/slot/perimeter or counting conclusions. -/
def GenericCompactSubsurfaceTarget : Prop :=
  ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ],
  Γ.FG → ¬IsCyclic Γ →
  ∀ (C : Set ℍ), Invariant Γ C → IsClosed C → GeodesicallyConvex C →
  (interior C).Nonempty → LocallyGeodesicBoundary C →
  OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤ →
  IsCompact (frontier (imageDomain Γ C)) →
  ∀ (b : ℕ) (eQ : (Fin b × LoopCircle) ≃ₜ physicalBoundary Γ C)
    (U : Set (Space Γ C)),
    IsCompact U → closure (interior U) = U → U ⊆ surfaceInterior Γ C →
  ∀ [PathConnectedSpace U] (k : ℕ) (eU : (Fin k × LoopCircle) ≃ₜ frontier U)
    (x : U),
    Function.Surjective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, Space Γ C)) x) →
    OrdinaryComplementTypes U ∧
      ∃ i : Fin b ↪ Fin k, ∀ j,
        (boundaryCircleLoop eQ j).UnorientedFreelyHomotopic (boundaryCircleLoop eU (i j))

end WP.V5.Stage1.SubsurfaceCandidate
