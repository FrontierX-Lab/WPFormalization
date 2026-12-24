import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyRecoveredPattern
import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyLabelRoundtrip
import Papers.WP.Proof.Local.FullTwoCarrierMatching.EmptyInjective

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.FullJointMatching
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceUnbox
variable {n r k1 k2:ℕ}(D:MulticurveCutData n r)(c d:Fin D.components)(hcd:c≠d)

abbrev EmptyPatternIndex (k:ℕ):={p:FullSlotPattern k//p.blocks=∅}

def EmptyPhysicalLabelPair:Type:=
  {PQ:(Fin k1≃CarrierSide D c)×(Fin k2≃CarrierSide D d)//
    (completeJointPattern D c d hcd PQ.1 PQ.2).blocks=∅}

/-- Read genuine physical labels from the whole b=0 matching inventory. -/
def emptyMatchingPhysical
    (a:Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property):
    EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd:=
  ⟨(emptyPhysicalFirst D c d a.1.val a.1.property a.2,
      emptyPhysicalSecond D c d a.1.val a.1.property a.2),by
    rw [emptyMatching_recovers_pattern]
    exact a.1.property⟩

theorem emptyMatchingPhysical_injective:Function.Injective
    (emptyMatchingPhysical (k1:=k1) (k2:=k2) D c d hcd):=by
  rintro ⟨⟨p,hp⟩,M⟩ ⟨⟨q,hq⟩,N⟩ h
  have hL:=congrArg (fun a:EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd=>a.val.1) h
  have hQ:=congrArg (fun a:EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd=>a.val.2) h
  have hpq:p=q:=
    (emptyMatching_recovers_pattern D c d hcd p hp M).symm.trans
      ((congrArg₂ (completeJointPattern D c d hcd) hL hQ).trans
        (emptyMatching_recovers_pattern D c d hcd q hq N))
  cases hpq
  have hMN:M=N:=empty_physical_labels_injective D c d hcd p hp (Prod.ext hL hQ)
  cases hMN
  rfl

variable (hc:D.ConnectedWithin Finset.univ)
include hc in
/-- Surjectivity is the explicit original two-vertex reconstruction,
not a count comparison or a hypothesized inverse. -/
theorem emptyMatchingPhysical_surjective:Function.Surjective
    (emptyMatchingPhysical (k1:=k1) (k2:=k2) D c d hcd):=by
  rintro ⟨⟨L,Q⟩,hp⟩
  let hRoots:=no_exterior_vertices D c d hcd L Q hc hp
  refine ⟨⟨⟨completeJointPattern D c d hcd L Q,hp⟩,
    emptyForward D c d hcd hRoots L Q hp⟩,?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact emptyForward_first D c d hcd hRoots L Q hp
  · exact emptyForward_second D c d hcd hRoots L Q hp

/-- Exact b=0 complete matching, retaining the two ORDERED selected roots,
all original cusp labels and the complete physical edge order/orientations. -/
def emptyCompleteMatchingEquiv:
    (Σp:EmptyPatternIndex (k1+k2),EmptyMatching D c d p.val p.property)≃
      EmptyPhysicalLabelPair (k1:=k1) (k2:=k2) D c d hcd:=
  Equiv.ofBijective (emptyMatchingPhysical D c d hcd)
    ⟨emptyMatchingPhysical_injective D c d hcd,emptyMatchingPhysical_surjective D c d hcd hc⟩

end WP.V5.Stage1.FullJointMatching
