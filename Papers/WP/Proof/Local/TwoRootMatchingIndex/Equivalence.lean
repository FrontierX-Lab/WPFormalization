import Papers.WP.Proof.Local.TwoRootMatchingIndex.Objects

/-! A genuine whole ordered-root matching is a torsor for the WHOLE fixed
physical-edge group. The proved rigidity, not a root assumption, removes
only vertex exchanges; all allowed loop flips remain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical
namespace WP.V5.Stage1.RootedMatchingIndex
open WP.External WP.V5.CutMatching WP.V5.Stage1.PairRigidity
variable {n r : ℕ} (D E : MulticurveCutData n r)
  (rootsD : Fin 2→Fin D.components) (rootsE : Fin 2→Fin E.components)
  (hc : E.ConnectedWithin Finset.univ) (h3 : 3≤E.components)
  (I0 : RootedMatching D E rootsD rootsE)

include hc h3 I0 in
/-- Every whole matching preserves BOTH original root colours, by applying
target rigidity to its actual difference from I0. -/
theorem whole_matching_roots (J : D.Isomorphism E) : ∀i : Fin 2,J.vertexEquiv (rootsD i)=rootsE i:=by
  intro i
  let a:=I0.val.symm.trans J
  have h:=connected_three_vertices_fixed E hc h3 a (I0.val.vertexEquiv (rootsD i))
  change J.vertexEquiv (I0.val.vertexEquiv.symm (I0.val.vertexEquiv (rootsD i)))=
    I0.val.vertexEquiv (rootsD i) at h
  have hj : J.vertexEquiv (rootsD i)=I0.val.vertexEquiv (rootsD i):=by
    simpa only [Equiv.symm_apply_apply] using h
  exact hj.trans (I0.property i)

/-- Forgetting the two root equations is a true equivalence in this scope. -/
def forgetRootEquiv : RootedMatching D E rootsD rootsE≃(D.Isomorphism E) where
  toFun:=Subtype.val
  invFun J:=⟨J,whole_matching_roots D E rootsD rootsE hc h3 I0 J⟩
  left_inv _:=Subtype.ext rfl
  right_inv _:=rfl

/-- Exact full flip-vector torsor, using the existing whole matchingAutEquiv.
No star, chosen root, suppressed seam or extra factor2 is introduced. -/
def rootedMatchingFlipEquiv : RootedMatching D E rootsD rootsE≃
    {b : Fin r→Bool // E.FlipPreserves b}:=
  (forgetRootEquiv D E rootsD rootsE hc h3 I0).trans
    ((matchingAutEquiv I0.val).trans
      {toFun:=fun a=>⟨a.flip,⟨a.vertexEquiv,a.genus_eq,a.cusp_eq,a.edge_eq⟩⟩
       invFun:=fun b=>⟨b.property.choose,b.val,b.property.choose_spec.1,
         b.property.choose_spec.2.1,b.property.choose_spec.2.2⟩
       left_inv:=by
         intro a
         apply isomorphism_ext
         · apply Equiv.ext
           intro v
           exact (connected_three_vertices_fixed E hc h3 _ v).trans
             (connected_three_vertices_fixed E hc h3 a v).symm
         · rfl
       right_inv:=by intro b;exact Subtype.ext rfl})

include hc h3 I0 in
/-- Full actual matching multiplicity is the original full orientation index. -/
theorem rooted_matching_card :
    Nat.card (RootedMatching D E rootsD rootsE)=E.orientationStabilizerIndex:=
  Nat.card_congr (rootedMatchingFlipEquiv D E rootsD rootsE hc h3 I0)

include hc h3 I0 in
theorem finite_rooted_matching : Finite (RootedMatching D E rootsD rootsE):=
  Finite.of_equiv {b : Fin r→Bool // E.FlipPreserves b}
    (rootedMatchingFlipEquiv D E rootsD rootsE hc h3 I0).symm

end WP.V5.Stage1.RootedMatchingIndex
