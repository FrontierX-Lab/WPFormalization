import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentColors.InteriorAngles
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

/-! The paired side at a fixed ORIGINAL finite-tree vertex/side is unique.
This is a proved finite-address fact, not a side-pairing decoder field. -/
noncomputable section
namespace WP.V5.Brownian.BC.ComponentPorts
open WP.V5.Brownian.BC.Geometry Common VertexRoot CyclicReroot ComponentPruning ComponentPatch ComponentIncidence ComponentAdmissible ComponentCuts ComponentOriginal ComponentColors

theorem nodeDirected_port_ne_zero (s : Shape) (v w : NodeIndex s) (j k : Fin 3)
    (h : nodeDirected s v j w k) : j≠0 := by
  obtain ⟨hk,b,hb,hj⟩ := h
  cases b <;> simp_all

theorem nodeDirected_not_to_root (s : Shape) (v : NodeIndex s) (j k : Fin 3) :
    ¬nodeDirected s v j (nodeRootIndex s) k := by
  rintro ⟨hk,b,hb,hj⟩
  rw [nodeRoot_address] at hb
  have hl := congrArg List.length hb
  simp only [List.length_nil,List.length_append,List.length_singleton] at hl
  omega

theorem nodeDirected_target_unique (s : Shape) (v w w' : NodeIndex s) (j k k' : Fin 3)
    (h : nodeDirected s v j w k) (h' : nodeDirected s v j w' k') : w=w' ∧ k=k' := by
  obtain ⟨hk,b,hb,hj⟩ := h
  obtain ⟨hk',b',hb',hj'⟩ := h'
  have he : b=b' := by cases b <;> cases b' <;> simp_all
  subst b'
  exact ⟨nodeAddress_injective s (hb.trans hb'.symm),hk.trans hk'.symm⟩

theorem nodeDirected_source_unique (s : Shape) (v v' w : NodeIndex s) (j j' k : Fin 3)
    (h : nodeDirected s v j w k) (h' : nodeDirected s v' j' w k) : v=v' ∧ j=j' := by
  obtain ⟨hk,b,hb,hj⟩ := h
  obtain ⟨hk',b',hb',hj'⟩ := h'
  have he := List.append_inj' (hb.symm.trans hb') (show ([b] : List Bool).length=[b'].length from rfl)
  have hbEq : b=b' := (List.cons.inj he.2).1
  subst b'
  exact ⟨nodeAddress_injective s he.1,hj.trans hj'.symm⟩

theorem nodePaired_unique (s : Shape) (v w w' : NodeIndex s) (j k k' : Fin 3)
    (h : nodePaired s v j w k) (h' : nodePaired s v j w' k') : w=w' ∧ k=k' := by
  rcases h with h | h <;> rcases h' with h' | h'
  · exact nodeDirected_target_unique s v w w' j k k' h h'
  · exact ((nodeDirected_port_ne_zero s v w j k h) h'.1).elim
  · exact ((nodeDirected_port_ne_zero s v w' j k' h') h.1).elim
  · exact nodeDirected_source_unique s w w' v k k' j h h'

theorem indexedPaired_unique (s : Shape) (v w w' : VertexIndex s) (j k k' : Fin 3)
    (h : indexedPaired s v j w k) (h' : indexedPaired s v j w' k') : w=w' ∧ k=k' := by
  cases v with
  | inl v =>
    cases w with
    | inl w => exact (indexedPaired_incoming_incoming _ _ _ _ _ h).elim
    | inr w =>
      cases w' with
      | inl w' => exact (indexedPaired_incoming_incoming _ _ _ _ _ h').elim
      | inr w' =>
        obtain ⟨hj,hk,hw⟩ := (indexedPaired_incoming _ _ _ _ _).mp h
        obtain ⟨hj',hk',hw'⟩ := (indexedPaired_incoming _ _ _ _ _).mp h'
        exact ⟨congrArg Sum.inr (hw.trans hw'.symm),hk.trans hk'.symm⟩
  | inr v =>
    cases w with
    | inl w =>
      obtain ⟨hk,hj,hv⟩ := (indexedPaired_incoming _ _ _ _ _).mp h.symm
      subst v
      cases w' with
      | inl w' =>
        obtain ⟨hk',hj',hv'⟩ := (indexedPaired_incoming _ _ _ _ _).mp h'.symm
        exact ⟨congrArg Sum.inl (Subsingleton.elim _ _),hk.trans hk'.symm⟩
      | inr w' =>
        rcases (indexedPaired_nodes _ _ _ _ _).mp h' with hd | hd
        · exact ((nodeDirected_port_ne_zero _ _ _ _ _ hd) hj).elim
        · exact (nodeDirected_not_to_root _ _ _ _ hd).elim
    | inr w =>
      cases w' with
      | inl w' =>
        obtain ⟨hk',hj,hv⟩ := (indexedPaired_incoming _ _ _ _ _).mp h'.symm
        subst v
        rcases (indexedPaired_nodes _ _ _ _ _).mp h with hd | hd
        · exact ((nodeDirected_port_ne_zero _ _ _ _ _ hd) hj).elim
        · exact (nodeDirected_not_to_root _ _ _ _ hd).elim
      | inr w' =>
        obtain ⟨hw,hk⟩ := nodePaired_unique s v w w' j k k'
          ((indexedPaired_nodes _ _ _ _ _).mp h) ((indexedPaired_nodes _ _ _ _ _).mp h')
        exact ⟨congrArg Sum.inr hw,hk⟩

theorem actual_finite_Paired_unique (t : FiniteTree) (v w w' : Vertex (.inl t)) (j k k' : Fin 3)
    (h : Paired (.inl t) v j w k) (h' : Paired (.inl t) v j w' k') : w=w' ∧ k=k' := by
  obtain ⟨v,rfl⟩ := (vertexIndexEquiv t).surjective v
  obtain ⟨w,rfl⟩ := (vertexIndexEquiv t).surjective w
  obtain ⟨w',rfl⟩ := (vertexIndexEquiv t).surjective w'
  obtain ⟨hw,hk⟩ := indexedPaired_unique t.1 v w w' j k k'
    ((actual_Paired_indexed t v j w k).mp h) ((actual_Paired_indexed t v j w' k').mp h')
  exact ⟨congrArg (vertexIndexEquiv t) hw,hk⟩

end WP.V5.Brownian.BC.ComponentPorts
