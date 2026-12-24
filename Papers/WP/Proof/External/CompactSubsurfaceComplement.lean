import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.Definitions
import Papers.WP.Proof.External.RelativeCompactSubsurfaceComplement

/-! ONE ordinary Stage1 deferral independently approved by Root.
The full exact generic scope is copied from the approved immutable candidate.
No ambient source/RN/network/metric budget/recording/statistic is in this input. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.SubsurfaceClassical
open Set WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.V5.Stage1.SubsurfaceCandidate

/-- Derived ordinary compact-subsurface topology. Source and exact approved
normal-premise derivation are in the accompanying immutable receipt. -/
theorem generic_compact_subsurface_complement :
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
 := by
  exact WP.V5.Stage1.SupportRelativeCandidate.strengthened_target_to_old_target
    WP.V5.Stage1.SupportRelativeClassical.compact_subsurface_relative_exterior

/-- Exact immutable generic proposition, obtained from the one ordinary leaf. -/
theorem classical_compact_subsurface_target : GenericCompactSubsurfaceTarget :=
  generic_compact_subsurface_complement

end WP.V5.Stage1.SubsurfaceClassical
