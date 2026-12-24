import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyData
import Papers.WP.Proof.Local.FullTwoCarrierMatching.TwoVertices

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
open WP.V5.Stage1.TwoRootContraction
/-- One edge flip is faithfully read from its zero germ. -/
theorem bool_zero_germ_injective (a b:Bool)
    (h:(if a then (0:Fin 2).rev else 0)=(if b then (0:Fin 2).rev else 0)):a=b:=by
  cases a <;> cases b
  · rfl
  · exact False.elim ((by decide:(0:Fin 2)≠(0:Fin 2).rev) h)
  · exact False.elim ((by decide:(0:Fin 2).rev≠0) h)
  · rfl

variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (p:FullSlotPattern (k1+k2))(hEmpty:p.blocks=∅)
 (M N:EmptyMatching D c d p hEmpty)
include hcd

/-- The actual physical slots determine the original edge enumeration. -/
theorem empty_edges_of_physical_labels
    (hL:emptyPhysicalFirst D c d p hEmpty M=emptyPhysicalFirst D c d p hEmpty N)
    (hQ:emptyPhysicalSecond D c d p hEmpty M=emptyPhysicalSecond D c d p hEmpty N):M.2.1=N.2.1:=by
  apply Equiv.ext
  intro f
  have hJ:=congrArg₂ (combinedLab D c d hcd) hL hQ
  have hp: (emptyEdgePair p M.2.1 f).val=(emptyEdgePair p N.2.1 f).val:=
    (emptyMatching_pairFiber D c d hcd p hEmpty M f).symm.trans
      ((congrArg (fun J=>pairFiber (contractedCut D c d hcd) (contractedRoot D c d hcd) J f) hJ).trans
        (emptyMatching_pairFiber D c d hcd p hEmpty N f))
  have he:=congrArg (Fintype.equivFin (EmptyPair p)) (Subtype.ext hp)
  simpa only [emptyEdgePair,Equiv.apply_symm_apply] using he

/-- Physical labellings determine every genuine matching data component,
not only its image cardinality. -/
theorem empty_physical_labels_injective:Function.Injective
    (fun M:EmptyMatching D c d p hEmpty=>
      (emptyPhysicalFirst D c d p hEmpty M,emptyPhysicalSecond D c d p hEmpty M)):=by
  intro M N h
  have hL:=congrArg Prod.fst h
  have hQ:=congrArg Prod.snd h
  have he:=empty_edges_of_physical_labels D c d hcd p hEmpty M N hL hQ
  have hcs:M.1=N.1:=by
    funext i
    exact (emptyCusp_forced D c d p hEmpty M i).trans (emptyCusp_forced D c d p hEmpty N i).symm
  have hv:emptyVertex D c d p hEmpty M=emptyVertex D c d p hEmpty N:=by
    apply Equiv.ext
    intro v
    exact (emptyVertex_forced D c d p hEmpty M v).trans (emptyVertex_forced D c d p hEmpty N v).symm
  have hJ:=congrArg₂ (combinedLab D c d hcd) hL hQ
  have hh:∀q:Fin r×Fin 2,M.2.2.val.halfEdgeEquiv q=N.2.2.val.halfEdgeEquiv q:=by
    intro q
    let J:=combinedLab D c d hcd (emptyPhysicalFirst D c d p hEmpty M) (emptyPhysicalSecond D c d p hEmpty M)
    let H:=J.trans (contractedAllSides D c d hcd (emptyMatching_all_roots D c d p hEmpty M))
    obtain ⟨i,hi⟩:=H.surjective q
    change (J i).val=q at hi
    have hm:=emptyMatching_combined_germ D c d hcd p hEmpty M i
    have hn:=emptyMatching_combined_germ D c d hcd p hEmpty N i
    have hj:=(congrArg (fun J=>Subtype.val (J i)) hJ)
    have hn':N.2.2.val.halfEdgeEquiv q=
        (@emptyGermSlotEquiv r k1 k2 p hEmpty N.2.1).symm i:=
      (congrArg N.2.2.val.halfEdgeEquiv (hi.symm.trans hj)).trans hn
    have hm':M.2.2.val.halfEdgeEquiv q=
        (@emptyGermSlotEquiv r k1 k2 p hEmpty M.2.1).symm i:=
      (congrArg M.2.2.val.halfEdgeEquiv hi.symm).trans hm
    exact hm'.trans ((congrArg (fun e=>(@emptyGermSlotEquiv r k1 k2 p hEmpty e).symm i) he).trans hn'.symm)
  have hf:emptyFlip D c d p hEmpty M=emptyFlip D c d p hEmpty N:=by
    funext f
    have h0:=congrArg (fun q:Fin r×Fin 2=>q.2) (hh (f,0))
    change (if emptyFlip D c d p hEmpty M f then (0:Fin 2).rev else 0)=
      (if emptyFlip D c d p hEmpty N f then (0:Fin 2).rev else 0) at h0
    exact bool_zero_germ_injective _ _ h0
  exact emptyMatching_data_ext D c d p hEmpty M N hcs he hv hf

end WP.V5.Stage1.FullJointMatching
