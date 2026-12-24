import Papers.WP.Proof.Local.TwoRootExactMatching.ContractedMatching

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

/-- Read only the ordinary vertex equivalence, with a flat codomain. -/
def readNominalVertex {nn rr kk:ℕ}(E:MulticurveCutData nn rr)
    (u:Fin E.components)(q:SlotPattern kk)(Q:NominalMatching E u q):
    Fin E.components≃Fin (Fintype.card (Vertex q)) := by
  rcases Q with ⟨gen,cs,e,I,hr⟩
  exact I.vertexEquiv

theorem contractVertex_inj_off_second {v w:Fin D.components}(hv:v≠d)(hw:w≠d)
    (h:contractVertex D c d hcd v=contractVertex D c d hcd w):v=w := by
  have he:collapse c d hcd v=collapse c d hcd w:=(retainedEnum d).injective h
  exact congrArg Subtype.val (by simpa only [collapse,dite_eq_right hv,dite_eq_right hw] using he)

/-- Contracting the normalized matching loses no data: the second root is
known, and its only redundant cusp colour is forced by the original cusp. -/
theorem normalContract_injective : Function.Injective (normalContractMatching D c d hcd p) := by
  intro M N h
  have hg:M.1=N.1:=by
    simpa only [normalContract_gen] using congrArg (fun Q:NominalMatching
      (contractedCut D c d hcd) (contractedRoot D c d hcd) p=>Q.1) h
  have hc:M.2.1=N.2.1:=by
    simpa only [normalContract_cusps] using congrArg (fun Q:NominalMatching
      (contractedCut D c d hcd) (contractedRoot D c d hcd) p=>Q.2.1) h
  have he:M.2.2.1=N.2.2.1:=by
    simpa only [normalContract_edge] using congrArg (fun Q:NominalMatching
      (contractedCut D c d hcd) (contractedRoot D c d hcd) p=>Q.2.2.1) h
  have hcol:M.2.2.2.1=N.2.2.2.1:=by
    funext i
    exact (normal_cusp_colour D c d p M i).trans (normal_cusp_colour D c d p N i).symm
  rcases M with ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩
  rcases N with ⟨gen',cs',e',col',J,h0',h1',hgen',hUnused'⟩
  change gen=gen' at hg
  cases hg
  change cs=cs' at hc
  cases hc
  change e=e' at he
  cases he
  change col=col' at hcol
  cases hcol
  have hf:I.flip=J.flip:=by
    simpa only [normalContract_flip] using congrArg (fun Q:NominalMatching
      (contractedCut D c d hcd) (contractedRoot D c d hcd) p=>Q.2.2.2.val.flip) h
  have hv:I.vertexEquiv=J.vertexEquiv:=by
    apply Equiv.ext
    intro v
    by_cases hdv:v=d
    · subst v
      exact h1.trans h1'.symm
    · have hi:I.vertexEquiv v≠Fin.last (Fintype.card (Vertex p)):=
        fun hh=>hdv (I.vertexEquiv.injective (hh.trans h1.symm))
      have hj:J.vertexEquiv v≠Fin.last (Fintype.card (Vertex p)):=
        fun hh=>hdv (J.vertexEquiv.injective (hh.trans h1'.symm))
      apply contractVertex_inj_off_second
        (nominalTwoCut p gen cs e (D.genus c) (D.genus d) col)
        (Fin.castSucc (root p)) (Fin.last (Fintype.card (Vertex p)))
        (ne_of_lt (Fin.castSucc_lt_last (root p))) hi hj
      have hv':=congrArg (readNominalVertex (contractedCut D c d hcd)
        (contractedRoot D c d hcd) p) h
      change (normalContractMatching D c d hcd p
          ⟨gen,cs,e,col,I,h0,h1,hgen,hUnused⟩).2.2.2.val.vertexEquiv=
          (normalContractMatching D c d hcd p
          ⟨gen,cs,e,col,J,h0',h1',hgen',hUnused'⟩).2.2.2.val.vertexEquiv at hv'
      exact (normalContract_vertex D c d hcd p gen cs e col I h0 h1 hgen hUnused v).symm.trans
        ((congrArg (fun V:Fin (D.components-1)≃Fin (Fintype.card (Vertex p))=>
          splitContractVertexEquiv (nominalCut p gen cs e) (V (contractVertex D c d hcd v))) hv').trans
          (normalContract_vertex D c d hcd p gen cs e col J h0' h1' hgen' hUnused' v))
  have hI:I=J:=WP.V5.CutMatching.isomorphism_ext I J hv hf
  cases hI
  rfl

end WP.V5.Stage1.JointMatchingExact
