import Papers.WP.Proof.RandomGeometry.V5BCNative.Classical.GraftedDeterministicRealization
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftRealizationProposal.Root

/-! The SAME actual fixed graft has its stored root and unnormalized infinite
area, and is not cofinite. Only deterministic realization is supplied prior. -/
noncomputable section
open scoped ENNReal
namespace WP.V5.Brownian.BC.ReviewedGraftGeometry
open Common VertexRoot FirstCut GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local.Representation

theorem actual_infinite_graft_realization (d : InfiniteStarSeed)
    (hd : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (he : ∀ M : ℝ,∃ k : ℕ,trajectoryLabel d.2.2.2.2.val k<M) :
    ∃ R : GraftDevelopingRealization (infiniteGraftedData d),
      ¬IsCofinite (actualGraftGroup R.atlas R.holonomy) ∧
      area (actualGraftGroup R.atlas R.holonomy) Set.univ=∞ ∧
      R.isometry (graftedAreaRoot (infiniteGraftedData d) R.regular.metric)=
        projection (actualGraftGroup R.atlas R.holonomy) d.2.1.2.2.2.val := by
  obtain ⟨R⟩ := Classical.published_grafted_deterministic_realization d hd hc he
  refine ⟨R,actual_infinite_graft_not_cofinite d R,?_,R.root_develops⟩
  exact R.area_mass.trans (actual_infinite_graft_area d R.regular)

end WP.V5.Brownian.BC.ReviewedGraftGeometry
