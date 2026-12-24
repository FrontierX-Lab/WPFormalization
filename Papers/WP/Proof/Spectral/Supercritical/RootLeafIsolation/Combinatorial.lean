import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Order

/-! A non-root-leaf edge has a genuinely strictly nested side. Together with
stable Euler charge this is strict nesting of the original cusp labels. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.RootLeafIsolation
open WP.External WP.RandomGeometry WP.Critical Finset
open scoped Classical
variable {n r:ℕ}(D:MulticurveCutData n r)

theorem root_leaf_of_no_nested_cusp_side (hc:D.ConnectedWithin univ)
    (side:Fin r→Finset (Fin D.components))(hside:∀e,D.IsSide e (side e))
    (hgenus:∀e,D.SideGenus (side e) 0)(hs:∀c,Stable (D.genus c) (D.boundaryCount c))
    (root:Fin D.components)(hroot:∀e,root∉side e)
    (e:Fin r)(hno:∀f:Fin r,f≠e→¬(D.cuspSet (side f)⊂D.cuspSet (side e) ∨D.cuspSet (side e)⊂D.cuspSet (side f))):
    (side e).card=1 ∧PlanarCut.parentEnd D side e=root:=by
  have hcuts:∀f,∃U,D.IsSide f U:=fun f=>⟨side f,hside f⟩
  have hint:=PlanarCut.internal_card_add_one D hc hcuts (side e) (hside e).2.2.2.1
  have hcard:(side e).card=1:=by
    by_contra hn
    have hpos:0<(side e).card:=Finset.card_pos.mpr (hside e).1
    obtain ⟨f,hf⟩:=Finset.card_pos.mp (show 0<(D.internalEdges (side e)).card by omega)
    have hfe:f≠e:=by
      intro he
      subst f
      have hh:D.edgeVertex (e,0)∈side e ∧D.edgeVertex (e,1)∈side e:=(Finset.mem_filter.mp hf).2
      have hx:=PlanarCut.side_crossing D e (side e) (hside e)
      unfold Xor at hx
      tauto
    have hsub:side f⊆side e:=side_subset_of_internal_edge D root f e (side f) (side e)
      (hside f) (hside e) (hroot f) (hroot e) hf
    have hproper:side f⊂side e:=Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,distinct_sides_ne D f e (side f) (side e) (hside f) (hside e) hfe⟩
    have hcusp:=strict_cusp_subset_of_planar_side_subset D hs f e (side f) (side e)
      (hside f) (hgenus f) (hside e) (hgenus e) hproper
    exact hno f hfe (Or.inl hcusp)
  refine ⟨hcard,?_⟩
  by_contra hp
  obtain ⟨f,hf⟩:=PlanarCut.exists_separating_side D hc side hside root
    (PlanarCut.parentEnd D side e) (Ne.symm hp)
  have hpm:PlanarCut.parentEnd D side e∈side f:=by
    have hr:=hroot f
    unfold Xor at hf
    tauto
  have hfe:f≠e:=by
    intro he
    subst f
    exact (PlanarCut.child_mem_parent_not D side hside e).2 hpm
  have heq:=PlanarCut.side_mem_iff_of_ne D f e (side f) (hside f) hfe.symm
  have hi:e∈D.internalEdges (side f):=by
    apply Finset.mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases PlanarCut.parent_child_endpoints D side e with ⟨h0,h1⟩|⟨h0,h1⟩
    · have hh:D.edgeVertex (e,0)∈side f:=by simpa only [h0] using hpm
      exact ⟨hh,heq.mp hh⟩
    · have hh:D.edgeVertex (e,1)∈side f:=by simpa only [h0] using hpm
      exact ⟨heq.mpr hh,hh⟩
  have hsub:side e⊆side f:=side_subset_of_internal_edge D root e f (side e) (side f)
    (hside e) (hside f) (hroot e) (hroot f) hi
  have hproper:side e⊂side f:=Finset.ssubset_iff_subset_ne.mpr
    ⟨hsub,distinct_sides_ne D e f (side e) (side f) (hside e) (hside f) hfe.symm⟩
  have hcusp:=strict_cusp_subset_of_planar_side_subset D hs e f (side e) (side f)
    (hside e) (hgenus e) (hside f) (hgenus f) hproper
  exact hno f hfe (Or.inr hcusp)

/-- The full source meaning: the side is the single actual child vertex,
its other endpoint is the root, and no original short edge remains inside. -/
theorem isolated_root_leaf_of_no_nested_cusp_side (hc:D.ConnectedWithin univ)
    (side:Fin r→Finset (Fin D.components))(hside:∀e,D.IsSide e (side e))
    (hgenus:∀e,D.SideGenus (side e) 0)(hs:∀c,Stable (D.genus c) (D.boundaryCount c))
    (root:Fin D.components)(hroot:∀e,root∉side e)
    (e:Fin r)(hno:∀f:Fin r,f≠e→¬(D.cuspSet (side f)⊂D.cuspSet (side e) ∨D.cuspSet (side e)⊂D.cuspSet (side f))):
    side e={PlanarCut.childEnd D side e} ∧PlanarCut.parentEnd D side e=root ∧D.internalEdges (side e)=∅:=by
  obtain ⟨hc1,hparent⟩:=root_leaf_of_no_nested_cusp_side D hc side hside hgenus hs root hroot e hno
  have hchild:PlanarCut.childEnd D side e∈side e:=(PlanarCut.child_mem_parent_not D side hside e).1
  have he:({PlanarCut.childEnd D side e}:Finset (Fin D.components))=side e:=
    Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hchild) (by simp [hc1])
  have hi:=PlanarCut.internal_card_add_one D hc (fun f=>⟨side f,hside f⟩) (side e) (hside e).2.2.2.1
  refine ⟨he.symm,hparent,Finset.card_eq_zero.mp ?_⟩
  omega

end WP.V5.Stage1.RootLeafIsolation
