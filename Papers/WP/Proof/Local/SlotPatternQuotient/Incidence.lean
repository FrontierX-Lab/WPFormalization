import Papers.WP.Proof.Local.SlotPatternQuotient.Relabel
import Papers.WP.Proof.Local.CutSlot.Labellings
import Papers.WP.Proof.Local.CutSlot.Records

/-! The S_k action is the relabelling of the COMPLETE actual physical side
set. Both sides of every self-edge remain different physical slots. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.SlotQuotient
open WP.External WP.V5.Local WP.V5.Local.CutSlot
variable {n r k : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)

def HasExterior : Prop := ∃q:CarrierSide D c,D.edgeVertex (q.val.1,q.val.2.rev)≠c

theorem exterior_of_lab (lab : Fin k≃CarrierSide D c)
    (he : ∃i,oppositeVertex D c lab i≠c) : HasExterior D c := by
  obtain ⟨i,hi⟩:=he
  exact ⟨lab i,hi⟩

theorem lab_exterior (he : HasExterior D c) (lab : Fin k≃CarrierSide D c) :
    ∃i,oppositeVertex D c lab i≠c := by
  obtain ⟨q,hq⟩:=he
  exact ⟨lab.symm q,by simpa only [oppositeVertex,Equiv.apply_symm_apply] using hq⟩

def actualPattern (he : HasExterior D c) (lab : Fin k≃CarrierSide D c) : SlotPattern k :=
  toSlotPattern D c lab (lab_exterior D c he lab)

def relabelLab (sigma : Equiv.Perm (Fin k)) (lab : Fin k≃CarrierSide D c) :
    Fin k≃CarrierSide D c := sigma.symm.trans lab

@[simp] theorem relabelLab_apply (sigma : Equiv.Perm (Fin k)) (lab : Fin k≃CarrierSide D c) (i : Fin k) :
    relabelLab D c sigma lab i=lab (sigma.symm i) := rfl

@[simp] theorem pairFiber_relabel (sigma : Equiv.Perm (Fin k))
    (lab : Fin k≃CarrierSide D c) (e : Fin r) :
    pairFiber D c (relabelLab D c sigma lab) e=mapSlots sigma (pairFiber D c lab e) := by
  ext i
  simp only [mem_pairFiber,mem_mapSlots,edgeOf,relabelLab_apply]

@[simp] theorem outerFiber_relabel (sigma : Equiv.Perm (Fin k))
    (lab : Fin k≃CarrierSide D c) (v : Fin D.components) :
    outerFiber D c (relabelLab D c sigma lab) v=mapSlots sigma (outerFiber D c lab v) := by
  ext i
  simp only [mem_outerFiber,mem_mapSlots,oppositeVertex,relabelLab_apply]

@[simp] theorem outsideVertices_relabel (sigma : Equiv.Perm (Fin k)) (lab : Fin k≃CarrierSide D c) :
    outsideVertices D c (relabelLab D c sigma lab)=outsideVertices D c lab := by
  ext v
  simp only [mem_outsideVertices,outerFiber_relabel,mapSlots,Finset.map_nonempty]

theorem actualPattern_relabel (he : HasExterior D c) (sigma : Equiv.Perm (Fin k))
    (lab : Fin k≃CarrierSide D c) :
    actualPattern D c he (relabelLab D c sigma lab)=sigma • actualPattern D c he lab := by
  apply pattern_ext
  · change (selfEdges D c).image (pairFiber D c (relabelLab D c sigma lab))=
      ((selfEdges D c).image (pairFiber D c lab)).image (mapSlots sigma)
    rw [Finset.image_image]
    exact Finset.image_congr (fun e _=>pairFiber_relabel D c sigma lab e)
  · change (outsideVertices D c (relabelLab D c sigma lab)).image
      (outerFiber D c (relabelLab D c sigma lab))=
      ((outsideVertices D c lab).image (outerFiber D c lab)).image (mapSlots sigma)
    rw [outsideVertices_relabel,Finset.image_image]
    exact Finset.image_congr (fun v _=>outerFiber_relabel D c sigma lab v)

/-- The ACTUAL k! labellings form one free S_k torsor, including loop sides. -/
def permutationLabellingEquiv (lab : Fin k≃CarrierSide D c) :
    Equiv.Perm (Fin k)≃(Fin k≃CarrierSide D c) where
  toFun:=fun sigma=>relabelLab D c sigma lab
  invFun:=fun other=>(other.trans lab.symm).symm
  left_inv:=by
    intro sigma
    apply Equiv.ext
    intro i
    simp [relabelLab]
  right_inv:=by
    intro other
    apply Equiv.ext
    intro i
    simp [relabelLab]
end WP.V5.SlotQuotient
