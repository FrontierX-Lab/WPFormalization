import Papers.WP.Proof.External.RationalDegreeOneHurewicz
import Papers.WP.Proof.Topology.CoreGenerator.Algebra

noncomputable section
namespace WP.V5.Stage1.CoreGenerator

/-- Genuine finite loop generators bound actual rational H1. The only
independent topology input is the approved ordinary loop-spanning theorem;
finite-dimensionality and the cardinal bound are proved here. -/
theorem rational_first_betti_finite_and_bound
    (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X)
    (s : Finset (FundamentalGroup X x))
    (hs : Subgroup.closure (s : Set (FundamentalGroup X x)) = ⊤) :
    Module.Finite ℚ (WP.Topology.RationalHomology.group X 1) ∧
      Module.finrank ℚ (WP.Topology.RationalHomology.group X 1) ≤ s.card := by
  obtain ⟨h,hh⟩ := rational_degree_one_loop_span X x
  exact ⟨finite_of_generator_span h hh s hs,finrank_le_generator_card h hh s hs⟩

end WP.V5.Stage1.CoreGenerator
