import Papers.WP.Proof.Local.TwoRootSkeleton.Skeleton

/-! Exact physical root-germ membership under the independent splitting. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.TwoRootSkeleton
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.TwoRootSplit
variable {n r : ℕ} (E : MulticurveCutData n r) (w : Fin E.components)
  (h0 h1 : ℕ) (s : CarrierSide E w→Fin 2)
  (c : {i : Fin n // E.cuspVertex i=w}→Fin 2)

theorem split_edge_first_iff (q : Fin r×Fin 2) :
    (splitRoot E w h0 h1 s c).edgeVertex q=Fin.castSucc w ↔
      ∃hq : E.edgeVertex q=w,s ⟨q,hq⟩=0:=by
  have hn : Fin.last E.components≠Fin.castSucc w:=Ne.symm (Fin.castSucc_ne_last w)
  by_cases hq : E.edgeVertex q=w
  · by_cases hz : s ⟨q,hq⟩=0
    · simp [splitRoot,hq,hz]
    · simp [splitRoot,hq,hz,hn]
  · simp [splitRoot,hq]

theorem split_edge_second_iff (q : Fin r×Fin 2) :
    (splitRoot E w h0 h1 s c).edgeVertex q=Fin.last E.components ↔
      ∃hq : E.edgeVertex q=w,s ⟨q,hq⟩≠0:=by
  by_cases hq : E.edgeVertex q=w
  · by_cases hz : s ⟨q,hq⟩=0
    · simp [splitRoot,hq,hz]
    · simp [splitRoot,hq,hz]
  · simp [splitRoot,hq]

end WP.V5.Stage1.TwoRootSkeleton
