import Papers.WP.Proof.Local.TwoRootContraction.Physical
import Papers.WP.Proof.Local.CutSlot.Exterior

/-! ONE complete exterior block catalogue, with actual original vertex
identity, genus and every labelled cusp retained across BOTH roots. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootContraction
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SlotQuotient
variable {n r : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components) (hcd : c≠d)

theorem contractVertex_surjective : Function.Surjective (contractVertex D c d hcd):=by
  intro v
  refine ⟨((retainedEnum d).symm v).val,?_⟩
  simp [contractVertex]

/-- Genuine connectedness of the finite contracted graph, from the
original paths; no geometric connectedness/model assumption is introduced. -/
theorem contracted_connected (hc : D.ConnectedWithin Finset.univ) :
    (contractedCut D c d hcd).ConnectedWithin Finset.univ:=by
  refine ⟨⟨contractedRoot D c d hcd,Finset.mem_univ _⟩,?_⟩
  have hAdj (x y : Fin D.components) (ha : D.AdjacentWithin Finset.univ x y) :
      (contractedCut D c d hcd).AdjacentWithin Finset.univ
        (contractVertex D c d hcd x) (contractVertex D c d hcd y):=by
    obtain ⟨_hx,_hy,e,he|he⟩:=ha
    · exact ⟨Finset.mem_univ _,Finset.mem_univ _,e,Or.inl
        ⟨congrArg (contractVertex D c d hcd) he.1,congrArg (contractVertex D c d hcd) he.2⟩⟩
    · exact ⟨Finset.mem_univ _,Finset.mem_univ _,e,Or.inr
        ⟨congrArg (contractVertex D c d hcd) he.1,congrArg (contractVertex D c d hcd) he.2⟩⟩
  have hPath {x y : Fin D.components} (hp : Relation.ReflTransGen (D.AdjacentWithin Finset.univ) x y) :
      Relation.ReflTransGen ((contractedCut D c d hcd).AdjacentWithin Finset.univ)
        (contractVertex D c d hcd x) (contractVertex D c d hcd y):=by
    induction hp with
    | refl=>exact .refl
    | tail _hp ha ih=>exact ih.tail (hAdj _ _ ha)
  intro a _ha b _hb
  obtain ⟨x,rfl⟩:=contractVertex_surjective D c d hcd a
  obtain ⟨y,rfl⟩:=contractVertex_surjective D c d hcd b
  exact hPath (hc.2 x (Finset.mem_univ _) y (Finset.mem_univ _))

/-- The original unselected vertices are retained individually, never
split into two unrelated root block catalogues. -/
def rootComplementEquiv : {v : Fin D.components //v≠c ∧ v≠d}≃
    {v : Fin (D.components-1)//v≠contractedRoot D c d hcd} where
  toFun v:=⟨retainedEnum d ⟨v.val,v.property.2⟩,by
    intro hh
    exact v.property.1 (congrArg Subtype.val ((retainedEnum d).injective hh))⟩
  invFun v:=⟨((retainedEnum d).symm v.val).val,by
    refine ⟨?_,((retainedEnum d).symm v.val).property⟩
    intro hh
    apply v.property
    apply (retainedEnum d).symm.injective
    apply Subtype.ext
    simpa [contractedRoot] using hh⟩
  left_inv v:=by apply Subtype.ext;simp
  right_inv v:=by apply Subtype.ext;simp

variable {k1 k2 : ℕ} (labc : Fin k1≃CarrierSide D c) (labd : Fin k2≃CarrierSide D d)
  (he : HasExterior (contractedCut D c d hcd) (contractedRoot D c d hcd))
  (hCover : ∀e : Fin r,∃b : Fin 2,D.edgeVertex (e,b)=c ∨ D.edgeVertex (e,b)=d)

/-- EVERY original exterior component corresponds to ONE actual global
pattern block, including a component incident to both original roots. -/
def outsideBlockDictionary (hc : D.ConnectedWithin Finset.univ) :
    {v : Fin D.components //v≠c ∧ v≠d}≃{b //b∈(twoRootPattern D c d hcd labc labd he).blocks}:=
  (rootComplementEquiv D c d hcd).trans
    ((Equiv.subtypeEquivRight (fun v=>by
      rw [outsideVertices_eq (contractedCut D c d hcd) (contractedRoot D c d hcd)
        (combinedLab D c d hcd labc labd) (contracted_all_edges_incident D c d hcd hCover)
        (contracted_connected D c d hcd hc)]
      simp)).trans
      (outsideBlockEquiv (contractedCut D c d hcd) (contractedRoot D c d hcd) (combinedLab D c d hcd labc labd)))

/-- Full original exterior genus is unchanged. The auxiliary root genus
is never substituted for either actual WP root genus. -/
theorem outside_genus_preserved (v : {v : Fin D.components //v≠c ∧ v≠d}) :
    (contractedCut D c d hcd).genus (rootComplementEquiv D c d hcd v).val=D.genus v.val:=by
  simp [rootComplementEquiv,contractedCut,v.property.1]

/-- Exact original cusp LABEL identity, stronger than a count equality.
No labelled cusp is lost or assigned twice between the two roots. -/
theorem outside_cusp_labels_preserved (v : {v : Fin D.components //v≠c ∧ v≠d}) (i : Fin n) :
    (contractedCut D c d hcd).cuspVertex i=(rootComplementEquiv D c d hcd v).val ↔ D.cuspVertex i=v.val:=by
  change retainedEnum d (collapse c d hcd (D.cuspVertex i))=retainedEnum d ⟨v.val,v.property.2⟩ ↔ _
  exact (retainedEnum d).injective.eq_iff.trans
    (collapse_eq_other_iff c d hcd ⟨v.val,v.property.2⟩ v.property.1 (D.cuspVertex i))

end WP.V5.Stage1.TwoRootContraction
