import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.TruncationCriterion

/-! The four original core fields in a cofinite ambient quotient. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps

/-- The closed core portion of the original ambient deep truncation is
compact when the same complete ambient quotient has finite area. -/
theorem original_core_compact_truncation_of_cofinite_ambient
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    OrbitSurface.area l.group univ ≠ ⊤ →
      IsCompact (imageDomain l.group (coreDomain Γ) \ parabolicThinPart l.group (1 / 8)) := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  intro hArea
  have hQ := isCompact_deepParabolicTruncation l.group hArea (1 / 8) (by norm_num)
  exact hQ.inter_left
    (imageDomain_closed l.group (coreDomain Γ) (core_invariant Γ l) (coreDomain_closed Γ))

/-- All four of the original geometry conclusions hold on the same core
when the complete original ambient quotient has finite area. -/
theorem original_core_geometry_of_cofinite_ambient
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
    (hnc : ¬IsCyclic Γ) :
    (letI := CoherentLift.lift_discrete Γ l
     letI := CoherentLift.lift_free Γ l
     OrbitSurface.area l.group univ ≠ ⊤) →
    (interior (coreDomain Γ)).Nonempty ∧
      LocallyGeodesicBoundary (coreDomain Γ) ∧
        letI := CoherentLift.lift_discrete Γ l
        letI := CoherentLift.lift_free Γ l
        OrbitSurface.area l.group (imageDomain l.group (coreDomain Γ)) ≠ ⊤ ∧
          IsCompact (OrbitSurface.projection l.group '' frontier (coreDomain Γ)) := by
  intro hArea
  have hI := coreDomain_interior_nonempty_of_noncyclic Γ l hnc
  exact ⟨hI,coreDomain_locallyGeodesicBoundary_of_nonempty_interior Γ hI,
    original_core_global_geometry_of_compact_truncation Γ l hnc
      (original_core_compact_truncation_of_cofinite_ambient Γ l hArea)⟩

end WP.V5.Stage1.FGCore
