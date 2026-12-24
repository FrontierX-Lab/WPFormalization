import Papers.WP.Proof.Local.TwoRootCodeFibres.Allocations
import Papers.WP.Proof.Local.TwoRootMatchingIndex.Weights

/-! The actual code's FORWARD rooted matching fibre is normalized by the
original D index. Reversal is proved explicitly, not inferred from a shadow. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical ENNReal
namespace WP.V5.Stage1.JointCodeFibres
open WP.External WP.V5.CutMatching WP.V5.Stage1.RootedMatchingIndex
variable {n r : ℕ} (D E : MulticurveCutData n r)
  (rootsD : Fin 2→Fin D.components) (rootsE : Fin 2→Fin E.components)

/-- Complete isomorphisms reverse with both root colours and all loop flips. -/
def rootedSymmEquiv : RootedMatching D E rootsD rootsE≃RootedMatching E D rootsE rootsD where
  toFun I:=⟨I.val.symm,fun i=>I.val.vertexEquiv.symm_apply_eq.mpr (I.property i).symm⟩
  invFun I:=⟨I.val.symm,fun i=>I.val.vertexEquiv.symm_apply_eq.mpr (I.property i).symm⟩
  left_inv I:=by
    apply Subtype.ext
    apply isomorphism_ext
    · rfl
    · rfl
  right_inv I:=by
    apply Subtype.ext
    apply isomorphism_ext
    · rfl
    · rfl

/-- The coefficient is the index of the original source D, even though
its complete matching points TOWARD the independent nominal descriptor E. -/
theorem forward_matching_NN_weight (hc : D.ConnectedWithin Finset.univ) (h3 : 3≤D.components)
    (I0 : RootedMatching D E rootsD rootsE) (v : ℝ≥0∞) :
    (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
      (∑'_I : RootedMatching D E rootsD rootsE,v)=v:=by
  have hs : (∑'_I : RootedMatching D E rootsD rootsE,v)=
      ∑'_I : RootedMatching E D rootsE rootsD,v:=
    Equiv.tsum_eq (rootedSymmEquiv D E rootsD rootsE) (fun _=>v)
  rw [hs]
  exact rooted_matching_NN_weight E D rootsE rootsD hc h3
    (rootedSymmEquiv D E rootsD rootsE I0) v

/-- Signed source weights retain the same original full-index normalization. -/
theorem forward_matching_real_weight (hc : D.ConnectedWithin Finset.univ) (h3 : 3≤D.components)
    (I0 : RootedMatching D E rootsD rootsE) (v : ℝ) :
    (D.orientationStabilizerIndex : ℝ)⁻¹*
      (∑'_I : RootedMatching D E rootsD rootsE,v)=v:=by
  have hs : (∑'_I : RootedMatching D E rootsD rootsE,v)=
      ∑'_I : RootedMatching E D rootsE rootsD,v:=
    Equiv.tsum_eq (rootedSymmEquiv D E rootsD rootsE) (fun _=>v)
  rw [hs]
  exact rooted_matching_real_weight E D rootsE rootsD hc h3
    (rootedSymmEquiv D E rootsD rootsE I0) v

/-- An unrealized target contributes zero. Keeping this indicator is essential
when the actual catalogue is subsequently summed exactly once. -/
theorem forward_matching_NN_indicator (hc : D.ConnectedWithin Finset.univ)
    (h3 : 3≤D.components) (v : ℝ≥0∞) :
    (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹*
      (∑'_I : RootedMatching D E rootsD rootsE,v)=
        if Nonempty (RootedMatching D E rootsD rootsE) then v else 0:=by
  classical
  by_cases h : Nonempty (RootedMatching D E rootsD rootsE)
  · simpa only [ite_eq_left_iff.mpr (fun hn=>False.elim (hn h))] using
      forward_matching_NN_weight D E rootsD rootsE hc h3 h.some v
  · rw [ite_eq_right_iff.mpr (fun hp=>False.elim (h hp))]
    let _ : IsEmpty (RootedMatching D E rootsD rootsE):=⟨fun I=>h ⟨I⟩⟩
    simp

end WP.V5.Stage1.JointCodeFibres
