import Papers.WP.Proof.RandomGeometry.V5BCNative.CanonicalGraftAtlas.Atlas

/-! Every given genuine normal realization uses this SAME explicit atlas,
original algebraic fold group and stored marked-point root frame. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.CanonicalGraftAtlas
open MeasureTheory Set VertexRoot GraftRealizationProposal GraftAtlasUnique
open WP.V5.Local WP.V5.Local.Representation

theorem actual_charts_eq_canonical {g : GraftedData} (R : GraftDevelopingRealization g) :
    R.atlas.chart=(canonicalGraftAtlas g).chart :=
  actual_graft_charts_unique R.regular.metric R.atlas (canonicalGraftAtlas g)

theorem actual_holonomy_eq_canonical {g : GraftedData} (R : GraftDevelopingRealization g) :
    graftHolonomyGroup R.atlas=graftHolonomyGroup (canonicalGraftAtlas g) :=
  actual_graft_holonomyGroup_unique R.regular.metric R.atlas (canonicalGraftAtlas g)

theorem canonicalHolonomyRegularity {g : GraftedData} (R : GraftDevelopingRealization g) :
    GraftHolonomyRegularity (canonicalGraftAtlas g) where
  closed := by rw [←actual_holonomy_eq_canonical R];exact R.holonomy.closed
  discrete := by rw [←actual_holonomy_eq_canonical R];exact R.holonomy.discrete
  torsionFree := by rw [←actual_holonomy_eq_canonical R];exact R.holonomy.torsionFree

theorem actual_group_eq_canonical {g : GraftedData} (R : GraftDevelopingRealization g) :
    actualGraftGroup R.atlas R.holonomy =
      actualGraftGroup (canonicalGraftAtlas g) (canonicalHolonomyRegularity R) := by
  apply Subtype.ext
  change SubgroupState.mk _ = SubgroupState.mk _
  apply congrArg SubgroupState.mk
  apply SetLike.coe_injective
  exact congrArg (fun G : Subgroup PSL2 => (G : Set PSL2)) (actual_holonomy_eq_canonical R)

theorem actual_rooted_state_eq_canonical {g : GraftedData} (R : GraftDevelopingRealization g) :
    graftRootedHolonomyState R = frameConjugate (graftRootFrame g)
      (actualGraftGroup (canonicalGraftAtlas g) (canonicalHolonomyRegularity R)).val := by
  unfold graftRootedHolonomyState
  rw [actual_group_eq_canonical R]

end WP.V5.Brownian.BC.CanonicalGraftAtlas
