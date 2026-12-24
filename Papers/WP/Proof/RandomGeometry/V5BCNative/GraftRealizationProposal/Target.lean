import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftRealizationProposal.Objects

/-! TYPE ONLY prior candidate: deterministic gluing with arbitrary finite
root blob (epsilon0 OR1), ONE strict pi/2 spine and all ordinary strict finite
children. The current-paper q/Palm/source and scaling assertions are absent. -/
noncomputable section
namespace WP.V5.Brownian.BC.GraftRealizationProposal
open Common VertexRoot FirstCut
open WP.V5.Brownian.BC.Geometry

/-- BC section7.1 complete Lemma33 proof70-71 with sections2-4 actual gluing,
and the explicit application to vertex-rooted T*infinity in Theorem34 proof72.
This is a DERIVED finite-head extension proposal, not a verbatim statement
and not covered by old Codew0-only0a11 permission. No inhabitant is declared. -/
def PriorGraftedDeterministicRealizationTarget : Prop :=
  ∀ d : InfiniteStarSeed,
    BlobPatchCell d.1 d.2.1.1 →
    (∀ j : OtherPort d.1 d.2.2.1,StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2) →
    (∀ M : ℝ,∃ k : ℕ,trajectoryLabel d.2.2.2.2.val k<M) →
      Nonempty (GraftDevelopingRealization (infiniteGraftedData d))

end WP.V5.Brownian.BC.GraftRealizationProposal
