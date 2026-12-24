import Papers.WP.Proof.Local.TwoRootCodeFibres.Normalization

/-! Sum the two ACTUAL root preimages before applying whole-cut
classification. There is no arbitrary invariant choice of a root. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical ENNReal
namespace WP.V5.Stage1.PairCatalogue
open WP.External WP.V5.CutMatching WP.V5.Stage1.RootedMatchingIndex
variable {n r : ℕ} (D E : MulticurveCutData n r)

/-- A whole isomorphism determines BOTH actual root preimages uniquely.
Original physical edge labels and all admissible loop flips remain present. -/
def allRootMatchesEquiv (rootsE : Fin 2→Fin E.components) :
    (ΣrootsD : Fin 2→Fin D.components,RootedMatching D E rootsD rootsE)≃D.Isomorphism E where
  toFun a:=a.2.val
  invFun I:=⟨fun i=>I.vertexEquiv.symm (rootsE i),I,fun i=>I.vertexEquiv.apply_symm_apply _⟩
  left_inv a:=by
    rcases a with ⟨rootsD,I,hI⟩
    have hr : (fun i=>I.vertexEquiv.symm (rootsE i))=rootsD:=by
      funext i
      exact I.vertexEquiv.symm_apply_eq.mpr (hI i).symm
    cases hr
    rfl
  right_inv _:=rfl

/-- The complete ordered-root sum loses no multiplicity. This identity is
valid even without graph rigidity and without selecting only star roots. -/
theorem all_ordered_roots_matching_tsum (rootsE : Fin 2→Fin E.components)
    (weight : D.Isomorphism E→ℝ≥0∞) :
    (∑'rootsD : Fin 2→Fin D.components,
      ∑'I : RootedMatching D E rootsD rootsE,weight I.val)=∑'I,weight I:=by
  rw [←ENNReal.tsum_sigma]
  exact Equiv.tsum_eq (allRootMatchesEquiv D E rootsE) weight

/-- Complete cut isomorphisms reverse, retaining every physical flip. -/
def wholeSymmEquiv : D.Isomorphism E≃E.Isomorphism D where
  toFun:=MulticurveCutData.Isomorphism.symm
  invFun:=MulticurveCutData.Isomorphism.symm
  left_inv I:=by apply isomorphism_ext <;> rfl
  right_inv I:=by apply isomorphism_ext <;> rfl

end WP.V5.Stage1.PairCatalogue
