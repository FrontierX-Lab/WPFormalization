import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.Definitions
import Papers.WP.Proof.External.ShortComplementaryRegionGeometry

/-! UNINHABITED ordinary source-review candidate. Only a compact embedded
subsurface U in an actual convex Fuchsian quotient occurs. There is no graph,
primitive curve, ambient supporting piece, filling or quantitative output. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SupportRelativeCandidate
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Stage1.SubsurfaceCandidate

/-- Actual range of a once-traversed circle in a complete boundary catalogue. -/
def indexedCircle {X : Type} [TopologicalSpace X] {A : Set X} {k : ℕ}
    (e : (Fin k × LoopCircle) ≃ₜ A) (i : Fin k) : Set X :=
  range (fun z : LoopCircle => (e (i, z)).val)

/-- A complementary disk with its ONE actual attaching circle, expressed
using its closure in the original surface. -/
def RelativeDisk {X : Type} [TopologicalSpace X] (V A : Set X) : Prop :=
  ∃ e : ClosedDisk ≃ₜ closure V,
    (fun z => (e z).val) '' {z : ClosedDisk | dist z.val 0 < 1} = V ∧
    (fun z => (e z).val) '' {z : ClosedDisk | dist z.val 0 = 1} = A

/-- A complementary collar retaining the PHYSICAL surface boundary B.
The endpoint zero is the attaching circle A; endpoint one is B, and the
complementary component includes that physical endpoint. -/
def RelativeBoundaryAnnulus {X : Type} [TopologicalSpace X]
    (V A B : Set X) : Prop :=
  ∃ e : (LoopCircle × unitInterval) ≃ₜ closure V,
    (fun z => (e z).val) '' {z : LoopCircle × unitInterval | 0 < z.2.val} = V ∧
    range (fun z : LoopCircle => (e (z, 0)).val) = A ∧
    range (fun z : LoopCircle => (e (z, 1)).val) = B

/-- A genuine end tail attached at A. The homeomorphism is onto the CLOSED
actual complement closure; composing with its inclusion is a closed
embedding, unlike an arbitrary open-annulus parametrization. -/
def RelativeCusp {X : Type} [TopologicalSpace X] (V A : Set X) : Prop :=
  ∃ e : (LoopCircle × Ici (0 : ℝ)) ≃ₜ closure V,
    (fun z => (e z).val) '' {z : LoopCircle × Ici (0 : ℝ) | 0 < z.2.val} = V ∧
    range (fun z : LoopCircle => (e (z, ⟨0, by simp⟩)).val) = A

/-- Candidate ordinary relative compact-subsurface classification. All
normal hypotheses are the SAME as the approved weak target. The only new
content is actual closure/attaching-circle/physical-boundary/end incidence.
There is NO assertion about an ambient support or any removed curve. -/
def GenericRelativeExteriorTarget : Prop :=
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
    ∀ p ∈ Uᶜ, ∃ i : Fin k,
      RelativeDisk (connectedComponentIn Uᶜ p) (indexedCircle eU i) ∨
      (∃ j : Fin b, RelativeBoundaryAnnulus (connectedComponentIn Uᶜ p)
        (indexedCircle eU i) (indexedCircle eQ j)) ∨
      RelativeCusp (connectedComponentIn Uᶜ p) (indexedCircle eU i)

/-- If independently approved, this ONE conjunction would replace the old
weak deferred source; it must never be installed as an additional duplicate
assumption. Currently this definition has no inhabitant. -/
def StrengthenedCompactSubsurfaceTarget : Prop :=
  GenericCompactSubsurfaceTarget ∧ GenericRelativeExteriorTarget

/-- Exact old proposition by genuine projection, preserving its FULL type. -/
theorem strengthened_target_to_old_target (T : StrengthenedCompactSubsurfaceTarget) :
    GenericCompactSubsurfaceTarget := T.1

end WP.V5.Stage1.SupportRelativeCandidate
