import Papers.WP.Proof.Local.BallBorel.WholePrimitiveBound
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! Lemma W.1 for the original primitive windows and the actual measured
PSL quotient balls. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Local.BallBorel

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Stage1.NativeQuotient

/-- Both assertions of Lemma W.1 on the actual native quotient. The uniform
cardinality bound is independent of the group. The reconstructed ball has the
same ambient distance, physical area and root as the original quotient ball. -/
theorem native_rootedPrimitiveBoundTarget :
    (∀ R : ℝ, ∃ M : ℕ, ∀ Γ : Subgroup PSL2,
      DiscreteTopology Γ → TorsionFree Γ →
      (primitiveWindow Γ R).Finite ∧ (primitiveWindow Γ R).ncard ≤ M) ∧
    ∀ (Γ : SurfaceGroup) (r : ℝ≥0),
      ∃ hfin : (primitiveWindow Γ.val.group (4 * (r : ℝ) + 1)).Finite,
        quotientBall quotientClassicalGeometry
          (generatedSurface (primitiveGoodConfiguration Γ (4 * (r : ℝ) + 1) hfin)) r =
        quotientBall quotientClassicalGeometry Γ r := by
  constructor
  · intro R
    obtain ⟨M, hM⟩ := UniformPrimitiveProof.uniform_primitiveWindow_bound R
    refine ⟨M, ?_⟩
    intro Γ hdisc hTF
    let := hdisc
    let := UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ hTF
    exact hM Γ
  · exact rootedPrimitiveBoundTarget.2 quotientClassicalGeometry

end WP.V5.Local.BallBorel
