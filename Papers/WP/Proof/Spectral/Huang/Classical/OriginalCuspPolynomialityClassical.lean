import Papers.WP.Proof.Spectral.Huang.SplitIntegralCusp
import Papers.WP.Proof.Spectral.Huang.Polynomial.ActualLimitCoefficients

/-! Independently published fixed-order cusp polynomiality only.
Primary Huang arXiv:2611.01477v1 Theorem3.11/(3.63--3.64), printedpp28--29,
with full proof and Lemma3.10 read locally. This theorem explicitly includes
all nonnegative integer cusp counts, and states deg_n κ_{j,n} <= j+1.
It is NOT a new coefficient-norm/zero-cusp transfer bound. The original
positive-n coefficient estimate retains its source range elsewhere.
-/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.ZeroCuspTransfer
open WP.External CriticalCountProof Polynomial

theorem original_cusp_polynomiality {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (j : ℕ) (hj : 1 ≤ j) (f : HuangTestSpace) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ j+1 ∧ ∀ n : ℕ,
      p.eval (n : ℝ) = originalCoefficients G H A j n f := by
  have hw : RetainedProof.WeightedEdgeControl A RecordsProof.longPart :=
    RecordsProof.long_weighted_fibre_integrable A
  obtain ⟨p, hp, hval⟩ :=
    RecordsProof.split_integral_cusp_polynomial G H A hw j hj (test_valid f)
  refine ⟨p, hp, fun n => ?_⟩
  have he := RecordsProof.split_coefficient_eq_limit G H A hw n j j f
    (testCutoff f) (testAmplitude f) hj le_rfl (test_valid f)
  exact (hval n).trans (he.trans (actualLimitCoefficients_eq_of_original G H A
    (originalCoefficients G H A) (originalExpansionConstant G H A) n
    (originalExpansionConstant_spec G H A).2 j hj f))

end WP.V5.Spectral.ZeroCuspTransfer
