import Papers.WP.Proof.Local.TwoRootSourceWeights.Slots
import Papers.WP.Proof.Local.CutEdgeReindex.LengthMeasure
import Papers.WP.Proof.Local.SourceSlotRealization.Lengths

/-! Actual prefix/suffix source vectors for two roots of ONE pattern,
using the existing positive physical edge reindexing, not new measures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.PairSourceWeight
open WP.External WP.V5.Local WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.GenuineChildCut WP.V5.Stage1.JointMatching
variable {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))

/-- The first complete source slot block, selecting both occurrences of
any loop and its own germ of a shared seam. -/
def firstSourceLengths (y : PositiveLengths (Fintype.card (SlotPattern.Edge p))) : PositiveLengths k1:=
  ⟨fun i=>p.slotLengths (fun e=>y.val (edgeLab p e)) (Fin.castAdd k2 i),by
    intro i
    change 0<p.slotLengths (fun e=>y.val (edgeLab p e)) (Fin.castAdd k2 i)
    rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
    exact y.property _⟩

/-- The second complete source block uses the SAME physical vector y. -/
def secondSourceLengths (y : PositiveLengths (Fintype.card (SlotPattern.Edge p))) : PositiveLengths k2:=
  ⟨fun i=>p.slotLengths (fun e=>y.val (edgeLab p e)) (Fin.natAdd k1 i),by
    intro i
    change 0<p.slotLengths (fun e=>y.val (edgeLab p e)) (Fin.natAdd k1 i)
    rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
    exact y.property _⟩

variable (D : MulticurveCutData n r) (c d : Fin D.components) (M : NormalMatching D c d p)

theorem first_source_vector (x : PositiveLengths r) :
    (firstSourceLengths p (positiveLengthEquiv M.2.2.1.symm x)).val=
      fun i=>x.val (edgeOf D c (firstPhysicalLab D c d p M) i):=by
  funext i
  change p.slotLengths (fun e=>(positiveLengthEquiv M.2.2.1.symm x).val (edgeLab p e))
    (Fin.castAdd k2 i)=_
  rw [source_slot_length p M.1 M.2.1]
  change x.val (M.2.2.1.symm (labData p M.1 M.2.1 (Fin.castAdd k2 i)).val.1)=_
  rw [←first_slot_edge D c d p M i,Equiv.symm_apply_apply]

theorem second_source_vector (x : PositiveLengths r) :
    (secondSourceLengths p (positiveLengthEquiv M.2.2.1.symm x)).val=
      fun i=>x.val (edgeOf D d (secondPhysicalLab D c d p M) i):=by
  funext i
  change p.slotLengths (fun e=>(positiveLengthEquiv M.2.2.1.symm x).val (edgeLab p e))
    (Fin.natAdd k1 i)=_
  rw [source_slot_length p M.1 M.2.1]
  change x.val (M.2.2.1.symm (labData p M.1 M.2.1 (Fin.natAdd k1 i)).val.1)=_
  rw [←second_slot_edge D c d p M i,Equiv.symm_apply_apply]

/-- The original physical Jacobian occurs ONCE after the existing edge
bijection, including shared seams. -/
theorem original_jacobian_once (x : PositiveLengths r) :
    (∏e : Fin (Fintype.card (SlotPattern.Edge p)),(positiveLengthEquiv M.2.2.1.symm x).val e)=
      ∏e : Fin r,x.val e:=by
  exact Equiv.prod_comp M.2.2.1.symm x.val

end WP.V5.Stage1.PairSourceWeight
