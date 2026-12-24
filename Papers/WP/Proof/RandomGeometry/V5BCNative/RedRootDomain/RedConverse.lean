import Papers.WP.Proof.RandomGeometry.V5BCNative.RedRootDomain.LeafEdges

/-! Converse on the SAME actual red-incoming patch: obtuse incoming cubic
angles imply exactly the original internal-noncut/boundary-cut clauses.
No blob coefficient or probability input is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

theorem redIncoming_rules_of_obtuse (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x)
    (hh : ∀ i : CubicIndex s, ¬headNonobtuse (cubicAngles s x i) 0) :
    PatchCutRules (redIncomingPatch s) x := by
  let t : FiniteTree := ⟨s,x⟩
  let E := vertexIndexEquiv t
  have hn (i : CubicIndex s) : ¬ NonobtuseHalf (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) 0 := by
    intro h
    exact hh i ((actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic t i) 0).mp h)
  have ho (i : CubicIndex s) (j : Fin 3) (hj : j=1 ∨ j=2) :
      NonobtuseHalf (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j := by
    have h := incoming_obtuse_outgoing_nonobtuse _ (strict_cubicAngles_positive s 0 x hx i) (hh i)
    apply (actual_NonobtuseHalf_head _ _ _ (actual_vertexAngles_cubic t i) j).mpr
    rcases hj with rfl | rfl
    · exact h.1
    · exact h.2
  have hleaf (i : LeafIndex s) (j : Fin 3) :
      NonobtuseHalf (.inl t) (E (vertexPartitionEquiv s (Sum.inr i))) j := by
    unfold NonobtuseHalf
    rw [actual_vertexAngles_leaf]
    trivial
  have hblack (i : LeafNodeIndex s) :
      ¬IsInterior (redIncomingPatch s) (vertexPartitionEquiv s (Sum.inr (Sum.inr i))) := by
    intro h
    have he := (isInterior_leaf_iff (redIncomingPatch s) (Sum.inr i)).mp h
    simpa [redIncomingPatch] using he
  have hrow : ∀ (i : CubicIndex s) (w : VertexIndex s) (j k : Fin 3),
      Paired (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j (E w) k →
      (IsInterior (redIncomingPatch s) (vertexPartitionEquiv s (Sum.inl i)) ∧ IsInterior (redIncomingPatch s) w →
        ¬CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j (E w) k) ∧
      (IsInterior (redIncomingPatch s) (vertexPartitionEquiv s (Sum.inl i)) ∧ ¬IsInterior (redIncomingPatch s) w →
        CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j (E w) k) ∧
      (¬IsInterior (redIncomingPatch s) (vertexPartitionEquiv s (Sum.inl i)) ∧ IsInterior (redIncomingPatch s) w →
        CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j (E w) k) := by
    intro i w j k hp
    obtain ⟨w,rfl⟩ := (vertexPartitionEquiv s).surjective w
    have hpi := (actual_Paired_indexed t _ j _ k).mp hp
    have hi := isInterior_cubic (redIncomingPatch s) i
    cases w with
    | inl z =>
      have hz := isInterior_cubic (redIncomingPatch s) z
      have hnc : ¬CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j
          (E (vertexPartitionEquiv s (Sum.inl z))) k := by
        rintro ⟨_,hN,hZ⟩
        rcases indexedPaired_has_zero s _ _ j k hpi with rfl | rfl
        · exact hn i hN
        · exact hn z hZ
      tauto
    | inr l =>
      cases l with
      | inl u =>
        cases u
        have hz : IsInterior (redIncomingPatch s) (vertexPartitionEquiv s (Sum.inr (Sum.inl ()))) :=
          redIncoming_interior_root s
        have hj := indexedPaired_cubic_root_port s i j k hpi
        have hnc : ¬CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j
            (E (vertexPartitionEquiv s (Sum.inr (Sum.inl ())))) k := by
          rintro ⟨_,hN,_⟩
          subst j
          exact hn i hN
        tauto
      | inr l =>
        have hz := hblack l
        have hc : CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) j
            (E (vertexPartitionEquiv s (Sum.inr (Sum.inr l)))) k :=
          ⟨hp,ho i j (indexedPaired_cubic_nonrootLeaf_port s i l j k hpi),hleaf _ k⟩
        tauto
  dsimp only [redIncomingPatch]
  intro v w j k hp
  obtain ⟨v,rfl⟩ := (vertexPartitionEquiv s).surjective v
  obtain ⟨w,rfl⟩ := (vertexPartitionEquiv s).surjective w
  cases v with
  | inl i => exact hrow i _ j k hp
  | inr v =>
    cases w with
    | inl i =>
      have hrev := hrow i (vertexPartitionEquiv s (Sum.inr v)) k j hp.symm
      have hsym : CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inr v))) j
          (E (vertexPartitionEquiv s (Sum.inl i))) k ↔
        CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inl i))) k
          (E (vertexPartitionEquiv s (Sum.inr v))) j := by
        unfold CutPair Paired
        tauto
      rw [hsym]
      tauto
    | inr w =>
      have hc : CutPair (.inl t) (E (vertexPartitionEquiv s (Sum.inr v))) j
          (E (vertexPartitionEquiv s (Sum.inr w))) k := ⟨hp,hleaf v j,hleaf w k⟩
      have hnot : ¬(IsInterior (redIncomingPatch s) (vertexPartitionEquiv s (Sum.inr v)) ∧
          IsInterior (redIncomingPatch s) (vertexPartitionEquiv s (Sum.inr w))) := by
        rintro ⟨hv,hw⟩
        have hv' : v=Sum.inl () := by
          simpa [redIncomingPatch,eq_comm] using (isInterior_leaf_iff (redIncomingPatch s) v).mp hv
        have hw' : w=Sum.inl () := by
          simpa [redIncomingPatch,eq_comm] using (isInterior_leaf_iff (redIncomingPatch s) w).mp hw
        subst v
        subst w
        have hpi := (actual_Paired_indexed t _ j _ k).mp hp
        rcases hpi with hpi | hpi
        · exact indexedDirected_to_incoming s _ _ () _ hpi
        · exact indexedDirected_to_incoming s _ _ () _ hpi
      tauto

theorem redIncoming_rules_iff_half (s : Shape) (x : Coordinates s) (hx : StrictAdmissible 0 s x) :
    PatchCutRules (redIncomingPatch s) x ↔
      ∀ i : CubicIndex s, (cubicAngles s x i).1+(cubicAngles s x i).2<Real.pi/2 := by
  constructor
  · exact redIncoming_rules_half s x hx
  · intro h
    apply redIncoming_rules_of_obtuse s x hx
    intro i
    exact (headNotNonobtuse_incoming_iff _ (strict_cubicAngles_positive s 0 x hx i)).mpr (h i)

end WP.V5.Brownian.BC.CyclicReroot
