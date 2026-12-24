import Mathlib.Topology.Connected.Clopen

noncomputable section
set_option autoImplicit false
universe u v
open Set
namespace WP.V5.Stage1.NativeFaces

lemma component_fibre_mk {X : Type u} [TopologicalSpace X] (U : Set X)
    (p : X) (hp : p ∈ U) :
    (Subtype.val '' ((ConnectedComponents.mk : U → ConnectedComponents U) ⁻¹'
      {ConnectedComponents.mk (⟨p,hp⟩:U)})) = connectedComponentIn U p := by
  rw [connectedComponentIn_eq_image hp]
  congr 1
  ext q
  change ConnectedComponents.mk q=ConnectedComponents.mk (⟨p,hp⟩:U) ↔
    q ∈ connectedComponent (⟨p,hp⟩:U)
  exact ConnectedComponents.coe_eq_coe'

variable {X : Type u} [TopologicalSpace X] {I : Type v}
    (U : Set X) (A : I → Set X) (hsub : ∀ i, A i ⊆ U)
    (hne : ∀ i, (A i).Nonempty)

def partitionComponent (i : I) : ConnectedComponents U :=
  ConnectedComponents.mk (⟨(hne i).choose,hsub i (hne i).choose_spec⟩ : U)

variable (hcomp : ∀ i, ∀ p ∈ A i, connectedComponentIn U p = A i)

include hcomp in
lemma partitionComponent_region (i : I) :
    (Subtype.val '' ((ConnectedComponents.mk : U → ConnectedComponents U) ⁻¹'
      {partitionComponent U A hsub hne i})) = A i := by
  unfold partitionComponent
  rw [component_fibre_mk]
  exact hcomp i _ (hne i).choose_spec

variable (hd : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hcover : (⋃ i, A i) = U)

include hcomp hd in
lemma partitionComponent_injective : Function.Injective (partitionComponent U A hsub hne) := by
  intro a b hab
  have he : A a=A b := by
    rw [←partitionComponent_region U A hsub hne hcomp a,
      ←partitionComponent_region U A hsub hne hcomp b,hab]
  by_contra hne'
  obtain ⟨p,hp⟩:=hne a
  exact Set.disjoint_left.mp (hd hne') hp (he ▸ hp)

include hcomp hcover in
lemma partitionComponent_surjective : Function.Surjective (partitionComponent U A hsub hne) := by
  intro c
  obtain ⟨p,rfl⟩:=ConnectedComponents.surjective_coe c
  have hpU : p.val ∈ ⋃ i,A i := hcover.symm ▸ p.property
  obtain ⟨i,hi⟩:=mem_iUnion.mp hpU
  have hp : p.val ∈ (Subtype.val '' ((ConnectedComponents.mk : U → ConnectedComponents U) ⁻¹'
      {partitionComponent U A hsub hne i})) := by
    rw [partitionComponent_region U A hsub hne hcomp i]
    exact hi
  obtain ⟨q,hq,hqp⟩:=hp
  have hqp' : q=p := Subtype.ext hqp
  exact ⟨i,(show ConnectedComponents.mk q=partitionComponent U A hsub hne i from hq).symm.trans
    (congrArg ConnectedComponents.mk hqp')⟩

include hcomp hd hcover in
def partitionComponentEquiv : I ≃ ConnectedComponents U :=
  Equiv.ofBijective (partitionComponent U A hsub hne)
    ⟨partitionComponent_injective U A hsub hne hcomp hd,
      partitionComponent_surjective U A hsub hne hcomp hcover⟩

end WP.V5.Stage1.NativeFaces
