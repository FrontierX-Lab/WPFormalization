import Papers.WP.Proof.Local.TwoRootCatalogue.Roots

/-! The exact original full-index cancellation in the connected three-vertex
scope. A pair need not be a star, and no extra root-exchange factor occurs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical ENNReal
namespace WP.V5.Stage1.PairCatalogue
open WP.External WP.V5.Stage1.RootedMatchingIndex
variable {n r : ℕ} (D E : MulticurveCutData n r)

/-- The full original source-index normalizes the whole matching fibre.
Graph rigidity was proved separately; no star hypothesis is introduced. -/
theorem whole_matching_NN_weight (hc : D.ConnectedWithin Finset.univ)
    (h3 : 3≤D.components) (I0 : D.Isomorphism E) (v : ℝ≥0∞) :
    (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*(∑'_I : D.Isomorphism E,v)=v:=by
  let d0 : Fin D.components:=⟨0,by omega⟩
  let rootsD : Fin 2→Fin D.components:=fun _=>d0
  let rootsE : Fin 2→Fin E.components:=fun _=>I0.vertexEquiv d0
  let J0 : RootedMatching E D rootsE rootsD:=⟨I0.symm,fun _=>I0.vertexEquiv.symm_apply_apply d0⟩
  have hs : (∑'_I : D.Isomorphism E,v)=∑'_I : E.Isomorphism D,v:=
    Equiv.tsum_eq (wholeSymmEquiv D E) (fun _=>v)
  have hr : (∑'_I : RootedMatching E D rootsE rootsD,v)=∑'_I : E.Isomorphism D,v:=
    Equiv.tsum_eq (forgetRootEquiv E D rootsE rootsD hc h3 J0) (fun _=>v)
  rw [hs,←hr]
  exact rooted_matching_NN_weight E D rootsE rootsD hc h3 J0 v

/-- Ordered actual roots are summed once before the SAME full-index
normalization; their order is retained, with no division by two. -/
theorem ordered_root_matching_NN_weight (hc : D.ConnectedWithin Finset.univ)
    (h3 : 3≤D.components) (I0 : D.Isomorphism E)
    (rootsE : Fin 2→Fin E.components) (v : ℝ≥0∞) :
    (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
      (∑'rootsD : Fin 2→Fin D.components,
        ∑'_I : RootedMatching D E rootsD rootsE,v)=v:=by
  rw [all_ordered_roots_matching_tsum D E rootsE (fun _=>v)]
  exact whole_matching_NN_weight D E hc h3 I0 v

end WP.V5.Stage1.PairCatalogue
