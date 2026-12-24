import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.RawReindex
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootBias.NormalizationAlgebra
import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Published

/-! OWN rebase from the independently published author angular recipe.
No prior recipe is asserted in this module and no current-paper result is
made a premise. All missing native-measure identities are proved here. -/
noncomputable section
namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common SourceTail FixedCutProduct P0RootProposal VertexRoot MeasureTheory Set
open scoped ENNReal

/-- Full normalized angular measures coincide, without hypotheses about
their mass and without introducing a Z/c_hat field. -/
theorem mutantRootMeasure_eq_authorRootMeasure : mutantRootMeasure=authorRootMeasure := by
  rw [mutantRootMeasure,mutantRootRaw_eq_author_scaled,authorRootMeasure]
  exact RootBias.normalized_smul authorRootRaw angularFactor angularFactor_pos.ne' angularFactor_ne_top

theorem modifiedRootLaw_eq_author (S : ClassicalSpineSource FixedCutProduct.halfType) :
    modifiedRootLaw S=authorModifiedRootLaw S := by
  rw [modifiedRootLaw,authorModifiedRootLaw,mutantRootMeasure_eq_authorRootMeasure]

/-- A precisely typed prior AUTHOR recipe suffices only after the OWN
literal angular-cell reindex and normalization identities proved above.
This theorem does not assert the prior premise or any v5 Palm/area result. -/
theorem native_prior_of_author (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource FixedCutProduct.halfType) (h : PriorAuthorRootFactorization S0 S) :
    PriorModifiedInfiniteRootFactorization S0 S := by
  obtain ⟨h0,ht,hm,j,hj,hf,hs,ha⟩ := h
  refine ⟨?_,?_,hm,j,hj,hf,?_,ha⟩
  · rw [mutantRootRaw_eq_author_scaled,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_pos angularFactor_pos.ne' h0.ne'
  · rw [mutantRootRaw_eq_author_scaled,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr angularFactor_ne_top) ht
  · rw [modifiedRootLaw_eq_author]
    exact hs

/-- The native K-biased actual root-patch statement now follows from ONLY
the approved author prior and the OWN full-measure dictionary, with no
native/Palm/area conclusion inserted into the external leaf. -/
theorem native_modified_root_factorization (S0 : ClassicalSpineSource rootType)
    (S : ClassicalSpineSource FixedCutProduct.halfType) : PriorModifiedInfiniteRootFactorization S0 S :=
  native_prior_of_author S0 S (Classical.published_author_root_factorization S0 S)

end WP.V5.Brownian.BC.P0AuthorRebase
