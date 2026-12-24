import Papers.WP.Proof.Local.BallBorel.Reconstruction
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology
import Papers.WP.Proof.Local.BallBorel.FullTarget

/-! The complete original ball-observable extension target, now with a real
proof of the paper-specific generation/reconstruction steps. Independently
classical roots, Chabauty topology and the existing measured-ball Borel
dictionary remain explicit audited external dependencies. -/

noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.MeasuredGeometry

/-- Full appT:99--105 assertion, on every actual discrete torsion-free PSL
group including infinite-area groups. Bounds, the good/bad definition and
primitive-window agreement are all conclusions. -/
theorem rootedBallBorelTarget (C : QuotientClassicalGeometry) : RootedBallBorelTarget C := by
  let := ClassicalTopology.secondCountableSubgroupState
  intro r F hF hB
  obtain ⟨E, hE, hbound, hmajorant, hgood, hbad⟩ :=
    bounded_borel_extension_on_generated_groups C r F hF hB
  refine ⟨E, hE, hbound, hmajorant, hgood, hbad, ?_⟩
  intro Gamma
  let hfin := finite_primitiveWindow Gamma.val.group (4 * (r : ℝ) + 1)
  refine ⟨hfin, ?_⟩
  exact (hgood (primitiveGoodConfiguration Gamma (4 * (r : ℝ) + 1) hfin)).trans
    (congrArg F (quotientBall_primitive_generated C Gamma r hfin))

end WP.V5.Local.BallBorel
