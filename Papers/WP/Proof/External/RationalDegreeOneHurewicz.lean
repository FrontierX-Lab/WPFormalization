import Papers.WP.Proof.Topology.CoreGenerator.HurewiczCandidate
import Vendor.HurewiczDegreeOne.RationalSingularLoopSpan

/-! One precisely approved ordinary degree-one Hurewicz corollary.
Hatcher Thm2A.1 (166–167) and Thm3A.3/Cor3A.4/Prop3A.5(3) (264–265).
Root independent review: rational-hurewicz-loop-span.md. This supplies no
surface, CW, finite-generation, Euler, SF or generator budget statement. -/
noncomputable section
namespace WP.V5.Stage1.CoreGenerator

/-- Ordinary loop classes span the actual rational singular H1. Surjectivity
onto the additive rational vector space is not asserted. -/
theorem rational_degree_one_loop_span
    (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    ∃ h : FundamentalGroup X x →* Multiplicative (WP.Topology.RationalHomology.group X 1),
      Submodule.span ℚ (Set.range (fun g => (h g).toAdd)) = ⊤ := by
  exact SingularLoopSpan.rational_singular_h1_loop_span X x

end WP.V5.Stage1.CoreGenerator
