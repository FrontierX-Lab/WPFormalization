import Papers.WP.Proof.Local.JointTupleKernel.Borel
import Papers.WP.Proof.Local.OverlapTupleTransport.PairCount

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal
namespace WP.V5.Stage1.JointTupleKernel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.FixedTuple

/-- Uniform original M_R^(2j) on the same complete subgroup, including
infinite-coarea groups and j=0; no root-region or area claim is folded in. -/
theorem uniform_quotientJointTupleSum_bound (R : ℝ) (hR : 0≤R) :
    ∃M : ℕ,∀(Gamma : SurfaceGroup) (j : ℕ)
      (F : (Fin j→PSL2)→(Fin j→PSL2)→ℝ≥0∞) (C : ℝ≥0∞),
      (∀a b,F a b≤C)→∀p : FrameBundle Gamma×FrameBundle Gamma,
        quotientJointTupleSum Gamma R j F p≤(M : ℝ≥0∞)^(2*j)*C:=by
  obtain ⟨M,hM⟩:=OverlapTransport.uniform_ordered_tuple_pair_sum_bound R hR
  refine ⟨M,?_⟩
  intro Gamma j F C hF p
  obtain ⟨h,hh⟩:=Quotient.mk_surjective p.1
  obtain ⟨k,hk⟩:=Quotient.mk_surjective p.2
  have he : p=(frameProjection Gamma h,frameProjection Gamma k):=by
    exact Prod.ext hh.symm hk.symm
  rw [he,quotientJointTupleSum_projection]
  exact hM Gamma j univ univ F C hF h k

end WP.V5.Stage1.JointTupleKernel
