import Papers.WP.Proof.Local.CutSlot.Records

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.Local.CutSlot
open WP.External
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
  (lab : Fin k ≃ CarrierSide D c)

lemma carrierSide_unique (p q : CarrierSide D c) (he : p.val.1=q.val.1)
    (hp : D.edgeVertex (p.val.1,p.val.2.rev) ≠ c) : p=q := by
  rcases p with ⟨⟨e,b⟩,hP⟩
  rcases q with ⟨⟨f,d⟩,hQ⟩
  change e=f at he
  subst f
  fin_cases b <;> fin_cases d
  · rfl
  · exact False.elim (hp hQ)
  · exact False.elim (hp hQ)
  · rfl

variable (hExterior : ∃ i : Fin k, oppositeVertex D c lab i ≠ c)

def edgeKey : (toSlotPattern D c lab hExterior).Edge → Fin r
  | Sum.inl s => ((selfPairEquiv D c lab).symm s).val
  | Sum.inr i => edgeOf D c lab i.val

lemma edgeKey_injective : Function.Injective (edgeKey D c lab hExterior) := by
  intro e f he
  rcases e with e | e <;> rcases f with f | f
  · apply congrArg Sum.inl
    apply (selfPairEquiv D c lab).symm.injective
    exact Subtype.ext he
  · have hn := (mem_externalSlots D c lab hExterior f.val).mp f.property
    apply False.elim
    apply hn
    apply (self_edge_iff D c lab f.val).mp
    change ((selfPairEquiv D c lab).symm e).val=edgeOf D c lab f.val at he
    rw [←he]
    exact ((selfPairEquiv D c lab).symm e).property
  · have hn := (mem_externalSlots D c lab hExterior e.val).mp e.property
    apply False.elim
    apply hn
    apply (self_edge_iff D c lab e.val).mp
    change edgeOf D c lab e.val=((selfPairEquiv D c lab).symm f).val at he
    rw [he]
    exact ((selfPairEquiv D c lab).symm f).property
  · apply congrArg Sum.inr
    apply Subtype.ext
    apply lab.injective
    exact carrierSide_unique D c (lab e.val) (lab f.val) he
      ((mem_externalSlots D c lab hExterior e.val).mp e.property)

/-- Every original cut edge must actually touch the carrier. This geometric
coupling is not inferred from a side embedding or assumed for arbitrary cuts. -/
lemma edgeKey_surjective (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c) :
    Function.Surjective (edgeKey D c lab hExterior) := by
  intro e
  by_cases he : e ∈ selfEdges D c
  · refine ⟨Sum.inl (selfPairEquiv D c lab ⟨e,he⟩),?_⟩
    change ((selfPairEquiv D c lab).symm (selfPairEquiv D c lab ⟨e,he⟩)).val=e
    simp only [Equiv.symm_apply_apply]
  · obtain ⟨b,hb⟩ := hStar e
    let i := lab.symm ⟨(e,b),hb⟩
    have hiKey : edgeOf D c lab i=e := by simp only [edgeOf,i,Equiv.apply_symm_apply]
    have hiExt : i ∈ (toSlotPattern D c lab hExterior).externalSlots := by
      apply (mem_externalSlots D c lab hExterior i).mpr
      intro hi
      apply he
      rw [←hiKey]
      exact (self_edge_iff D c lab i).mpr hi
    exact ⟨Sum.inr ⟨i,hiExt⟩,hiKey⟩

/-- One genuine edge/twist circle for each actual incident cut edge. Self-pairs
use one edge, keeping their two slots without a factor2 or an extra edge. -/
def edgeEquiv (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c) :
    (toSlotPattern D c lab hExterior).Edge ≃ Fin r :=
  Equiv.ofBijective (edgeKey D c lab hExterior)
    ⟨edgeKey_injective D c lab hExterior,edgeKey_surjective D c lab hExterior hStar⟩

lemma twistJacobian_eq (hStar : ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e,b)=c) (x : Fin r → ℝ) :
    (toSlotPattern D c lab hExterior).twistJacobian (fun e => x (edgeKey D c lab hExterior e))=
      ∏ e : Fin r, x e :=
  Equiv.prod_comp (edgeEquiv D c lab hExterior hStar) x

end WP.V5.Local.CutSlot
