import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentOriginal.OriginalInclusion
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! On the ORIGINAL complete tree, retention means no cut was crossed along
the original downward address. Literal uncut connectivity preserves this
predicate, including the separately classified incoming original red vertex. -/
noncomputable section
open _root_.Classical
namespace WP.V5.Brownian.BC.ComponentOriginal
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts

def retainedOriginalNode : (t : AngleTree) → NodeIndex (packAngleTree t).1 → Prop :=
  BinaryTree.rec (fun _ => True) (fun ab l r L R => Sum.elim (fun _ => True)
    (Sum.elim (fun i => ¬cutAt ab.1 l ∧ L i) (fun i => ¬cutAt ab.2 r ∧ R i)))

def retainedOriginalVertex (t : AngleTree) : VertexIndex (packAngleTree t).1 → Prop :=
  Sum.elim (fun _ => rootHeadIncomingRed t=true) (retainedOriginalNode t)

theorem retainedOriginal_nodeRoot (t : AngleTree) :
    retainedOriginalNode t (nodeRootIndex (packAngleTree t).1) := by cases t <;> trivial

theorem retainedOriginal_nodeDirected (t : AngleTree) : allPositive t →
    ∀ (v w : NodeIndex (packAngleTree t).1) (j k : Fin 3),
    nodeDirected (packAngleTree t).1 v j w k → ¬(nodeHalf t v j ∧ nodeHalf t w k) →
      (retainedOriginalNode t v ↔ retainedOriginalNode t w) := by
  induction t with
  | nil => intro ht v w j k hd hn; exact (nodeDirected_nil _ _ _ _ hd).elim
  | node ab l r hl hr =>
    rintro ⟨hab,hL,hR⟩ v w j k hd hn
    change nodeDirected (.node () (packAngleTree l).1 (packAngleTree r).1) v j w k at hd
    rcases v with v | (v | v)
    · rcases w with w | (w | w)
      · exact (nodeDirected_root_root _ _ _ _ _ _ hd).elim
      · obtain ⟨rfl,rfl,rfl⟩ := (nodeDirected_root_left _ _ _ _ _ _).mp hd
        have hc : ¬cutAt ab.1 l := by
          intro hc
          apply hn
          exact ⟨(headNonobtuse_left_iff ab hab).mpr hc.1,
            (nodeHalf_root_iff l (allPositive_positiveHead l hL)).mpr hc.2⟩
        exact iff_of_true trivial ⟨hc,retainedOriginal_nodeRoot l⟩
      · obtain ⟨rfl,rfl,rfl⟩ := (nodeDirected_root_right _ _ _ _ _ _).mp hd
        have hc : ¬cutAt ab.2 r := by
          intro hc
          apply hn
          exact ⟨(headNonobtuse_right_iff ab hab).mpr hc.1,
            (nodeHalf_root_iff r (allPositive_positiveHead r hR)).mpr hc.2⟩
        exact iff_of_true trivial ⟨hc,retainedOriginal_nodeRoot r⟩
    · rcases w with w | (w | w)
      · exact (nodeDirected_left_root _ _ _ _ _ _ hd).elim
      · exact and_congr Iff.rfl (hl hL v w j k ((nodeDirected_left_left _ _ _ _ _ _).mp hd) hn)
      · exact (nodeDirected_left_right _ _ _ _ _ _ hd).elim
    · rcases w with w | (w | w)
      · exact (nodeDirected_right_root _ _ _ _ _ _ hd).elim
      · exact (nodeDirected_right_left _ _ _ _ _ _ hd).elim
      · exact and_congr Iff.rfl (hr hR v w j k ((nodeDirected_right_right _ _ _ _ _ _).mp hd) hn)

theorem retainedOriginal_directed (t : AngleTree) (ht : allPositive t)
    (v w : VertexIndex (packAngleTree t).1) (j k : Fin 3)
    (hd : indexedDirected (packAngleTree t).1 v j w k)
    (hn : ¬(angularHalf t v j ∧ angularHalf t w k)) :
    retainedOriginalVertex t v ↔ retainedOriginalVertex t w := by
  cases v with
  | inl v =>
    cases w with
    | inl w => exact (indexedDirected_to_incoming _ _ _ _ _ hd).elim
    | inr w =>
      obtain ⟨rfl,rfl,rfl⟩ := (indexedDirected_incoming _ _ _ _ _).mp hd
      have hh : ¬incomingNonobtuse t := by
        intro hi
        exact hn ⟨trivial,(nodeHalf_root_iff t (allPositive_positiveHead t ht)).mpr hi⟩
      exact iff_of_true (decide_eq_true hh) (retainedOriginal_nodeRoot t)
  | inr v =>
    cases w with
    | inl w => exact (indexedDirected_to_incoming _ _ _ _ _ hd).elim
    | inr w =>
      exact retainedOriginal_nodeDirected t ht v w j k ((indexedDirected_nodes _ _ _ _ _).mp hd) hn

theorem retainedOriginal_noncut (t : AngleTree) (ht : allPositive t)
    (v w : VertexIndex (packAngleTree t).1)
    (h : NoncutNeighbours (.inl (packAngleTree t))
      (vertexIndexEquiv (packAngleTree t) v) (vertexIndexEquiv (packAngleTree t) w)) :
    retainedOriginalVertex t v ↔ retainedOriginalVertex t w := by
  obtain ⟨j,k,hp,hn⟩ := h
  have hc : ¬(angularHalf t v j ∧ angularHalf t w k) := by
    intro hh
    exact hn ⟨(actual_angularHalf t v j).mpr hh.1,(actual_angularHalf t w k).mpr hh.2⟩
  rcases (actual_Paired_indexed (packAngleTree t) v j w k).mp hp with hd | hd
  · exact retainedOriginal_directed t ht v w j k hd hc
  · exact (retainedOriginal_directed t ht w v k j hd (by tauto)).symm

theorem retainedOriginal_eqvGen (t : AngleTree) (ht : allPositive t)
    (v w : Vertex (.inl (packAngleTree t)))
    (h : Relation.EqvGen (NoncutNeighbours (.inl (packAngleTree t))) v w) :
    retainedOriginalVertex t ((vertexIndexEquiv (packAngleTree t)).symm v) ↔
      retainedOriginalVertex t ((vertexIndexEquiv (packAngleTree t)).symm w) := by
  induction h with
  | rel a b h =>
    obtain ⟨a,rfl⟩ := (vertexIndexEquiv (packAngleTree t)).surjective a
    obtain ⟨b,rfl⟩ := (vertexIndexEquiv (packAngleTree t)).surjective b
    simpa only [Equiv.symm_apply_apply] using retainedOriginal_noncut t ht a b h
  | refl a => rfl
  | symm a b h ih => exact ih.symm
  | trans a b d hab hbd ihab ihbd => exact ihab.trans ihbd

theorem original_head_blob_retained (t : AngleTree) (ht : allPositive t)
    (v : Vertex (.inl (packAngleTree t)))
    (h : blobProjection (.inl (packAngleTree t)) v=blobProjection (.inl (packAngleTree t)) (headVertex t)) :
    retainedOriginalVertex t ((vertexIndexEquiv (packAngleTree t)).symm v) := by
  have hh : retainedOriginalVertex t ((vertexIndexEquiv (packAngleTree t)).symm (headVertex t)) := by
    have he : vertexIndexEquiv (packAngleTree t) (Sum.inr (nodeRootIndex (packAngleTree t).1))=headVertex t := by
      apply Subtype.ext
      rw [actual_vertexIndex_val]
      change some (nodeAddress (packAngleTree t).1 (nodeRootIndex (packAngleTree t).1))=some []
      rw [nodeRoot_address]
    rw [←he,Equiv.symm_apply_apply]
    exact retainedOriginal_nodeRoot t
  exact (retainedOriginal_eqvGen t ht v (headVertex t) ((blobProjection_eq_iff _ _ _).mp h)).mpr hh

end WP.V5.Brownian.BC.ComponentOriginal
