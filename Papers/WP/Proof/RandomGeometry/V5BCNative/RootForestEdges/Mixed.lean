import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestEdges.PairTools

/-! A literal tree edge from outside a complete address cone can only enter
its first vertex, through port zero. This is a finite address argument. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootForestEdges
open Common VertexRoot P0RootProposal RootForestAddresses
open WP.V5.Brownian.BC.Geometry

lemma paired_outside_cone (c : Code) (u v : Vertex c) (A p : List Bool)
    (hv : v.val=some (A++p)) (hNo : ∀ q : List Bool,u.val≠some (A++q))
    (j k : Fin 3) (hp : Paired c u j v k) : p=[] ∧ k=0 := by
  rcases hp with h | h
  · obtain ⟨hk,a,hva,hroot | hchild⟩ := h
    · obtain ⟨ha,_,_⟩ := hroot
      have he : A++p=[] := Option.some.inj (hv.symm.trans (hva.trans (congrArg some ha)))
      exact ⟨(List.append_eq_nil_iff.mp he).2,hk⟩
    · obtain ⟨r,b,ha,hur,_⟩ := hchild
      refine ⟨?_,hk⟩
      by_contra hne
      have he : A++p=r++[b] := Option.some.inj (hv.symm.trans hva) |>.trans ha
      have hlen : A.length≤r.length := by
        have hl := congrArg List.length he
        have hpLen : 0<p.length := List.length_pos_iff.mpr hne
        simp only [List.length_append,List.length_singleton] at hl
        omega
      have hAp : A.IsPrefix (r++[b]) := ⟨p,he⟩
      obtain ⟨q,hq⟩ := List.prefix_of_prefix_length_le hAp (List.prefix_append r [b]) hlen
      exact hNo q (hur.trans (congrArg some hq.symm))
  · obtain ⟨_,a,hua,hroot | hchild⟩ := h
    · obtain ⟨_,hvn,_⟩ := hroot
      rw [hv] at hvn
      cases hvn
    · obtain ⟨r,b,ha,hvr,_⟩ := hchild
      have hr : r=A++p := Option.some.inj (hvr.symm.trans hv)
      have hu : u.val=some (A++(p++[b])) := by
        rw [hua,ha,hr,List.append_assoc]
      exact False.elim (hNo (p++[b]) hu)

lemma actual_mixed_ports (w : Spine 0) (d : RootInfiniteSeed) (hd : RootRepresents w d)
    (m : PatchRootMark d.1) (e : Vertex (.inr w) ≃ GraftVertex (rootGraftedData d m))
    (hAddr : ∀ z : RootAddressCarrier d,
      (e.symm (rootGraftCarrierEquiv d m z)).val=rootSourceAddress d z)
    (i : InteriorIndex d.1) (j : BlackPort d.1)
    (v : RealChildVertex (rootChildrenCode d j)) (a b : Fin 3)
    (hp : Paired (.inr w) (e.symm (Sum.inl i)) a (e.symm (Sum.inr ⟨j,v⟩)) b) :
    v=firstChildVertex (rootGraftedData d m) j ∧ b=0 := by
  have hu := actual_source_patch_address w d m e hAddr i
  have hv := actual_source_child_address w d m e hAddr j v
  have hNo (q : List Bool) : (e.symm (Sum.inl i)).val≠some (rootPortPath d j++q) := by
    rw [hu]
    exact actual_patch_not_below_port d hd.1 i j q
  obtain ⟨he,hb⟩ := paired_outside_cone (.inr w) _ _ _ _ hv hNo a b hp
  refine ⟨?_,hb⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [real_child_address,he]
  rfl

end WP.V5.Brownian.BC.RootForestEdges
