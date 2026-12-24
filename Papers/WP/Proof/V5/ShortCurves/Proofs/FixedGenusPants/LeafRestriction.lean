import Papers.WP.Proof.Critical.CutRestrictionCombinatorics
import Papers.WP.Proof.RandomGeometry.PantsCutClassification

/-! Genuine finite-cut naturality for the all-genus HT observable. In genus
zero the old H.planarSide interface is not used; the original one-edge cut
and an actual ordinary restriction/gluing record identify the same curve. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.Critical Finset
open scoped Classical

variable {n r : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n 1}
  {e : Fin r} (R : D.Gluing (singletonEdge e) E)

@[simp] lemma singleEdge_apply (i : Fin 1) : (singletonEdge e) i = e := rfl

def vertexFiber (v : Fin E.components) : Finset (Fin D.components) :=
  Finset.univ.filter (fun c => R.vertexMap c = v)

@[simp] lemma mem_vertexFiber (v : Fin E.components) (c : Fin D.components) :
    c ∈ vertexFiber R v ↔ R.vertexMap c = v := by
  simp [vertexFiber]

lemma vertexFiber_cuspSet (v : Fin E.components) :
    D.cuspSet (vertexFiber R v) = E.cuspSet {v} := by
  ext j
  simp only [MulticurveCutData.cuspSet, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_vertexFiber, Finset.mem_singleton]
  exact (R.cusp_eq j).symm ▸ Iff.rfl

lemma not_mem_singletonEdge_iff (j : Fin r) :
    j ∉ Set.range (singletonEdge e) ↔ j ≠ e := by
  simp [Set.mem_range, singleEdge_apply, eq_comm]

/-- The entire preimage of a coarse pants leaf has only one fine component.
The proof uses exact gluing Euler arithmetic and stability, not any count law. -/
lemma coarse_pants_leaf_fiber_singleton (v : Fin E.components)
    (hv : PantsLeafData E 0 v)
    (hs : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) :
    (vertexFiber R v).card = 1 := by
  classical
  let U := vertexFiber R v
  have hxor : Xor (R.vertexMap (D.edgeVertex (e,0)) = v)
      (R.vertexMap (D.edgeVertex (e,1)) = v) := by
    have hx : Xor (E.edgeVertex (0,0) = v) (E.edgeVertex (0,1) = v) := by
      have hh : (0 : Fin 1) ∈ E.crossingEdges {v} := by rw [hv.crossing]; simp
      simpa only [MulticurveCutData.crossingEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] using hh
    have h0 := R.edge_eq 0 0
    have h1 := R.edge_eq 0 1
    cases hb : R.flip 0 <;> simp [hb] at h0 h1
    · simpa only [h0, h1] using hx
    · simpa only [h0, h1, _root_.xor_comm] using hx
  have hcross : D.crossingEdges U = {e} := by
    ext j
    by_cases hj : j = e
    · subst j
      simpa only [MulticurveCutData.crossingEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, U, mem_vertexFiber, Finset.mem_singleton, eq_self, iff_true] using hxor
    · have hd := R.deleted_same_vertex j ((not_mem_singletonEdge_iff j).mpr hj)
      simp [MulticurveCutData.crossingEdges, U, hj, hd, Xor]
  have hint : D.internalEdges U = Finset.univ.filter (fun j =>
      j ∉ Set.range (singletonEdge e) ∧ R.vertexMap (D.edgeVertex (j,0)) = v) := by
    ext j
    by_cases hj : j = e
    · subst j
      have hn : ¬ (R.vertexMap (D.edgeVertex (e,0)) = v ∧
          R.vertexMap (D.edgeVertex (e,1)) = v) := by
        rcases hxor with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> tauto
      simp [MulticurveCutData.internalEdges, U, hn]
    · have hd := R.deleted_same_vertex j ((not_mem_singletonEdge_iff j).mpr hj)
      simp only [MulticurveCutData.internalEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, U, mem_vertexFiber, hd]
      constructor
      · intro h
        exact ⟨(not_mem_singletonEdge_iff j).mpr hj, h.1⟩
      · intro h
        exact ⟨h.2, h.2⟩
  have hgenus := R.genus_euler v
  change E.genus v + U.card = (∑ c ∈ U, D.genus c) + _ + 1 at hgenus
  rw [hv.genus_zero, ← hint] at hgenus
  have hinc := cut_boundary_incidence_sum D U
  have hcusp : (D.cuspSet U).card = 2 := by
    rw [vertexFiber_cuspSet R v]
    exact hv.two_cusps
  rw [hcusp, hcross, Finset.card_singleton] at hinc
  have hcost : 3 * U.card ≤ 2 * (∑ c ∈ U, D.genus c) + ∑ c ∈ U, D.boundaryCount c := by
    calc
      _ = ∑ _c ∈ U, 3 := by simp [mul_comm]
      _ ≤ ∑ c ∈ U, (2*D.genus c + D.boundaryCount c) :=
        Finset.sum_le_sum (fun c _ => hs c)
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  obtain ⟨c, hc⟩ := R.vertex_surjective v
  have hpos : 0 < U.card := Finset.card_pos.mpr ⟨c, (mem_vertexFiber R v c).mpr hc⟩
  change U.card = 1
  omega

/-- A coarse two-cusp pants side is a genuine fine pants leaf. This is the
normal cross-order dictionary needed by the original genus-zero count. -/
theorem coarse_pants_leaf_lifts (v : Fin E.components) (hv : PantsLeafData E 0 v)
    (hs : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) :
    ∃ c : Fin D.components, R.vertexMap c = v ∧ PantsLeafData D e c := by
  classical
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (coarse_pants_leaf_fiber_singleton R v hv hs)
  have hmap : R.vertexMap c = v := (mem_vertexFiber R v c).mp (by rw [hc]; simp)
  have hgenus := R.genus_euler v
  have hcross : D.crossingEdges {c} = {e} := by
    ext j
    have hm : ∀ d, R.vertexMap d = v ↔ d = c := by
      intro d
      rw [← mem_vertexFiber, hc, Finset.mem_singleton]
    by_cases hj : j = e
    · subst j
      have hh : Xor (E.edgeVertex (0,0) = v) (E.edgeVertex (0,1) = v) := by
        have q : (0 : Fin 1) ∈ E.crossingEdges {v} := by rw [hv.crossing]; simp
        simpa only [MulticurveCutData.crossingEdges, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton] using q
      have h0 := R.edge_eq 0 0
      have h1 := R.edge_eq 0 1
      cases hb : R.flip 0 <;> simp [hb] at h0 h1
      · simpa [MulticurveCutData.crossingEdges, ← hm, h0, h1] using hh
      · simpa [MulticurveCutData.crossingEdges, ← hm, h0, h1, _root_.xor_comm] using hh
    · have hd := R.deleted_same_vertex j ((not_mem_singletonEdge_iff j).mpr hj)
      simp [MulticurveCutData.crossingEdges, ← hm, hd, hj, Xor]
  have hcusp : (D.cuspSet {c}).card = 2 := by
    rw [← hc, vertexFiber_cuspSet R v]
    exact hv.two_cusps
  have hU : Finset.univ.filter (fun d => R.vertexMap d = v) = {c} := hc
  rw [hv.genus_zero, hU, Finset.card_singleton, Finset.sum_singleton] at hgenus
  have hz : D.genus c = 0 := by omega
  have hint : D.internalEdges {c} = ∅ := by
    have hcost := cut_boundary_incidence_sum D {c}
    rw [Finset.sum_singleton, hcusp, hcross, Finset.card_singleton] at hcost
    have hinternal : (D.internalEdges {c}).card = 0 := by
      have hi : (D.internalEdges {c}).card ≤
          (Finset.univ.filter (fun j => j ∉ Set.range (singletonEdge e) ∧
            R.vertexMap (D.edgeVertex (j,0)) = v)).card := by
        apply Finset.card_le_card
        intro j hj
        have hd : D.edgeVertex (j,0)=c ∧ D.edgeVertex (j,1)=c := by
          simpa [MulticurveCutData.internalEdges] using hj
        have hje : j ≠ e := by
          intro he
          subst j
          have hec : e ∉ D.crossingEdges {c} := by simp [MulticurveCutData.crossingEdges, hd, Xor]
          simp [hcross] at hec
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (not_mem_singletonEdge_iff j).mpr hje, hd.1 ▸ hmap⟩
      omega
    exact Finset.card_eq_zero.mp hinternal
  exact ⟨c, hmap, hz, hcusp, hint, hcross⟩

/-- A fine pants leaf cannot be attached to another fine vertex through
deleted edges: its only incident edge is the retained physical curve. -/
lemma fine_pants_leaf_fiber_single (c : Fin D.components) (hc : PantsLeafData D e c)
    (a : Fin D.components) (ha : R.vertexMap a = R.vertexMap c) : a = c := by
  have hstop {b : Fin D.components}
      (h : Relation.ReflTransGen (D.DeletedAdjacent (singletonEdge e)) c b) : b = c := by
    induction h with
    | refl => rfl
    | @tail b d _ hbd ih =>
      obtain ⟨j, hj, hends⟩ := hbd
      have hj' : j ≠ e := (not_mem_singletonEdge_iff j).mp hj
      rcases hends with h | h
      · exact (hj' ((pantsLeaf_edge_iff D e c hc j).mp (Or.inl (h.1.trans ih)))).elim
      · exact (hj' ((pantsLeaf_edge_iff D e c hc j).mp (Or.inr (h.1.trans ih)))).elim
  exact hstop (R.fiber_connected c a ha.symm)

/-- Restricting to the SAME physical curve carries its fine pants leaf to
a coarse pants leaf, retaining its two original cusp labels and zero genus. -/
theorem fine_pants_leaf_descends (c : Fin D.components) (hc : PantsLeafData D e c) :
    PantsLeafData E 0 (R.vertexMap c) := by
  classical
  let v := R.vertexMap c
  have hm (d : Fin D.components) : R.vertexMap d = v ↔ d = c := by
    constructor
    · exact fine_pants_leaf_fiber_single R c hc d
    · rintro rfl
      rfl
  have hU : vertexFiber R v = {c} := by
    ext d
    simp only [mem_vertexFiber, Finset.mem_singleton, hm]
  have hdel : Finset.univ.filter (fun j => j ∉ Set.range (singletonEdge e) ∧
      R.vertexMap (D.edgeVertex (j,0)) = v) = ∅ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_and]
    intro hj hmap
    exact (not_mem_singletonEdge_iff j).mp hj
      ((pantsLeaf_edge_iff D e c hc j).mp (Or.inl ((hm _).mp hmap)))
  have hg := R.genus_euler v
  rw [show Finset.univ.filter (fun d => R.vertexMap d = v) = {c} from hU,
    Finset.card_singleton, Finset.sum_singleton, hdel, Finset.card_empty,
    hc.genus_zero] at hg
  have hgen : E.genus v = 0 := by omega
  have hcusps : (E.cuspSet {v}).card = 2 := by
    rw [← vertexFiber_cuspSet R v, hU]
    exact hc.two_cusps
  have hxor : Xor (E.edgeVertex (0,0) = v) (E.edgeVertex (0,1) = v) := by
    have hx : Xor (D.edgeVertex (e,0) = c) (D.edgeVertex (e,1) = c) := by
      have q : e ∈ D.crossingEdges {c} := by rw [hc.crossing]; simp
      simpa only [MulticurveCutData.crossingEdges, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_singleton] using q
    have h0 := R.edge_eq 0 0
    have h1 := R.edge_eq 0 1
    cases hb : R.flip 0 <;> simp [hb] at h0 h1
    · simpa only [h0, h1, hm] using hx
    · simpa only [h0, h1, hm, _root_.xor_comm] using hx
  have hcross : E.crossingEdges {v} = {0} := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simpa only [MulticurveCutData.crossingEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, eq_self, iff_true] using hxor
  have hint : E.internalEdges {v} = ∅ := by
    ext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp only [MulticurveCutData.internalEdges, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rcases hxor with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> tauto
  exact ⟨hgen, hcusps, hint, hcross⟩

end WP.V5.Stage1.HTMoments
