import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.StrongClassical

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.FGCore.Classical
open Set WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel

/-- Ordinary finite-type convex-core geometry, expressed on the actual
coherent quotient and the existing closed hull of genuine axes.

Independent source: Borthwick--Judge--Perry, CMH 80 (2005), 483--515:
p485 finite generation implies geometric finiteness; pp485--487 cusp/funnel
decomposition; p504 the core is the hull of closed geodesics or equivalently
the surface with funnels removed; p506 its double has finite area.

This derived ordinary formulation has no source carrier, supporting-piece,
RN realization, perimeter/genus budget or recording/statistical conclusion.
The precise axes-hull and actual hyperbolic-area translation is registered
in classical-input.json and remains an explicit Stage1 external dependency. -/
theorem finitelyGenerated_core_geometry (Γ : Subgroup PSL2)
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (l : SL2Lift Γ)
    (hfg : Γ.FG) (hnc : ¬IsCyclic Γ) :
    (interior (CoreCover.coreDomain Γ)).Nonempty ∧
      ConvexDomain.LocallyGeodesicBoundary (CoreCover.coreDomain Γ) ∧
        letI := CoherentLift.lift_discrete Γ l
        letI := CoherentLift.lift_free Γ l
        OrbitSurface.area l.group (ConvexDomain.imageDomain l.group (CoreCover.coreDomain Γ)) ≠ ⊤ := by
  have h := WP.V5.Stage1.StrongFGCore.Classical.finitelyGenerated_core_geometry Γ l hfg hnc
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end WP.V5.Stage1.FGCore.Classical
