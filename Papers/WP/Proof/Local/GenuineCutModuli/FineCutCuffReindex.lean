import Papers.WP.Proof.Local.GenuineCutModuli.CutGluingUniqueness

/-! A fine diagram may be read in the measured parent chart’s cuff order.
The induced coarse diagram retains its original ordered physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 630000

open Set Function
open scoped BigOperators

namespace WP.External.MulticurveCutData

variable {n r q : ℕ} {C : MulticurveCutData n r} {D : MulticurveCutData n q}
  {I : Fin q ↪ Fin r}

/-- Read each fine cuff in the specified physical chart order. -/
def reindexFineCuffs (C : MulticurveCutData n r) (e : Fin r ≃ Fin r) : MulticurveCutData n r where
  components := C.components
  genus := C.genus
  cuspVertex := C.cuspVertex
  edgeVertex p := C.edgeVertex (e p.1,p.2)

private theorem mem_range_inverse_comp (e : Fin r ≃ Fin r) (I : Fin q ↪ Fin r) (i : Fin r) :
    i ∈ range (I.trans e.symm.toEmbedding) ↔ e i ∈ range I := by
  constructor
  · rintro ⟨j,hj⟩
    refine ⟨j,?_⟩
    simpa only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.apply_symm_apply] using congrArg e hj
  · rintro ⟨j,hj⟩
    exact ⟨j,e.symm_apply_eq.mpr hj⟩

/-- Fine edge permutations change only the injection of retained cuffs.
The exact coarsening still refers to its original numbered sides. -/
def Gluing.reindexFineCuffs (G : C.Gluing I D) (e : Fin r ≃ Fin r) :
    (C.reindexFineCuffs e).Gluing (I.trans e.symm.toEmbedding) D := by
  classical
  let J := I.trans e.symm.toEmbedding
  let C' := C.reindexFineCuffs e
  have hRange (j : Fin r) : j ∈ range J ↔ e j ∈ range I :=
    mem_range_inverse_comp e I j
  refine ⟨G.vertexMap,G.vertex_surjective,G.flip,G.cusp_eq,?_ ,?_ ,?_ ,?_⟩
  · intro i j
    change D.edgeVertex (i,j) =
      G.vertexMap (C.edgeVertex (e (e.symm (I i)),if G.flip i then j.rev else j))
    rw [e.apply_symm_apply]
    exact G.edge_eq i j
  · intro j hj
    exact G.deleted_same_vertex (e j) (fun he => hj ((hRange j).mpr he))
  · intro v w h
    have hPath := G.fiber_connected v w h
    clear h
    induction hPath with
    | refl => exact .refl
    | tail _ hStep ih =>
      apply ih.tail
      obtain ⟨i,hi,hs⟩ := hStep
      refine ⟨e.symm i,?_,?_⟩
      · intro hj
        apply hi
        simpa only [e.apply_symm_apply] using (hRange (e.symm i)).mp hj
      · simpa only [C',MulticurveCutData.reindexFineCuffs,e.apply_symm_apply] using hs
  · intro d
    have hCuff :
        (Finset.univ.filter fun i => i ∉ range J ∧ G.vertexMap (C'.edgeVertex (i,0)) = d).map
            e.toEmbedding =
          Finset.univ.filter fun j => j ∉ range I ∧ G.vertexMap (C.edgeVertex (j,0)) = d := by
      ext j
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [Finset.mem_map]
      constructor
      · rintro ⟨k,hk,he⟩
        change e k = e i at he
        have hki : k = i := e.injective he
        subst k
        have h := (Finset.mem_filter.mp hk).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he' => h.1 ((hRange i).mpr he'),h.2⟩
      · intro hi
        have h := (Finset.mem_filter.mp hi).2
        exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h' => h.1 ((hRange i).mp h'),h.2⟩,rfl⟩
    have hCard : (Finset.univ.filter fun i => i ∉ range J ∧
        G.vertexMap (C'.edgeVertex (i,0)) = d).card =
        (Finset.univ.filter fun j => j ∉ range I ∧ G.vertexMap (C.edgeVertex (j,0)) = d).card := by
      rw [← hCuff,Finset.card_map]
    rw [hCard]
    exact G.genus_euler d


/-- Transport the exact fine cuff count and its retained-slot embedding. -/
def Gluing.castFineRank {r' : ℕ} (G : C.Gluing I D) (h : r = r') :
    (h ▸ C).Gluing (I.trans (finCongr h).toEmbedding) D := by
  subst r'
  exact G

end WP.External.MulticurveCutData
