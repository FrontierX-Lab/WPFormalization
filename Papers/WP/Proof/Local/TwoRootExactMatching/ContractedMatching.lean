import Papers.WP.Proof.Local.TwoRootExactMatching.SplitContraction
import Papers.WP.Proof.Local.TwoRootExactMatching.CuspColours

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.JointMatchingExact
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization
open WP.V5.SlotMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSplit
open WP.V5.Stage1.TwoRootContraction WP.V5.Stage1.JointMatching
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)
 (p:SlotPattern (k1+k2))

/-- Contract both selected roots of a COMPLETE joint matching. No information
about the outside genera, labelled cusps, physical edge order or flips changes. -/
def normalContractMatching (M:NormalMatching D c d p):
    NominalMatching (contractedCut D c d hcd) (contractedRoot D c d hcd) p := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  let E:=nominalCut p gen cs e
  let N:=splitContractIsomorphism E (root p) (D.genus c) (D.genus d)
    (nominalSideColour p gen cs e) (fun i=>col i.val) hgen
  let J:=contractIsomorphism I c d (Fin.castSucc (root p))
    (Fin.last (Fintype.card (Vertex p))) hcd
    (ne_of_lt (Fin.castSucc_lt_last (root p))) h0 h1
  refine ⟨gen,cs,e,J.trans N.symm,?_⟩
  change N.vertexEquiv.symm (J.vertexEquiv (contractedRoot D c d hcd))=root p
  apply N.vertexEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact (contracted_root_commutes I c d (Fin.castSucc (root p))
    (Fin.last (Fintype.card (Vertex p))) hcd
    (ne_of_lt (Fin.castSucc_lt_last (root p))) h0 h1).trans
    (contract_split_root E (root p) (D.genus c) (D.genus d)
      (nominalSideColour p gen cs e) (fun i=>col i.val))

@[simp] theorem normalContract_gen (M:NormalMatching D c d p):
    (normalContractMatching D c d hcd p M).1=M.1 := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  rfl

@[simp] theorem normalContract_cusps (M:NormalMatching D c d p):
    (normalContractMatching D c d hcd p M).2.1=M.2.1 := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  rfl

@[simp] theorem normalContract_edge (M:NormalMatching D c d p):
    (normalContractMatching D c d hcd p M).2.2.1=M.2.2.1 := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  rfl

@[simp] theorem normalContract_flip (M:NormalMatching D c d p):
    (normalContractMatching D c d hcd p M).2.2.2.val.flip=M.2.2.2.2.val.flip := by
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  funext q
  change (I.flip q ^^ false)=I.flip q
  cases I.flip q <;> rfl

variable (gen:Fin (Fintype.card (Vertex p))→ℕ)
 (cs:Fin n→Fin (Fintype.card (Vertex p)))
 (e:Fin r≃Fin (Fintype.card p.Edge))(col:Fin n→Fin 2)
 (I:D.Isomorphism (nominalTwoCut p gen cs e (D.genus c) (D.genus d) col))
 (h0:I.vertexEquiv c=Fin.castSucc (root p))
 (h1:I.vertexEquiv d=Fin.last (Fintype.card (Vertex p)))
 (hgen:gen (root p)=D.genus c+D.genus d)
 (hUnused:∀i,cs i≠root p→col i=1)

/-- The original vertex map commutes with the true contraction. -/
theorem normalContract_vertex (v:Fin D.components):
    splitContractVertexEquiv (nominalCut p gen cs e)
      ((normalContractMatching D c d hcd p ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩).2.2.2.val.vertexEquiv
        (contractVertex D c d hcd v))=
    contractVertex (nominalTwoCut p gen cs e (D.genus c) (D.genus d) col)
      (Fin.castSucc (root p)) (Fin.last (Fintype.card (Vertex p)))
      (ne_of_lt (Fin.castSucc_lt_last (root p))) (I.vertexEquiv v) := by
  change (splitContractVertexEquiv (nominalCut p gen cs e))
    ((splitContractVertexEquiv (nominalCut p gen cs e)).symm
      (contractedVertexEquiv I d (Fin.last (Fintype.card (Vertex p))) h1
        (contractVertex D c d hcd v)))=_
  rw [Equiv.apply_symm_apply]
  exact contracted_vertex_commutes I c d (Fin.castSucc (root p))
    (Fin.last (Fintype.card (Vertex p))) hcd
    (ne_of_lt (Fin.castSucc_lt_last (root p))) h0 h1 v

end WP.V5.Stage1.JointMatchingExact
