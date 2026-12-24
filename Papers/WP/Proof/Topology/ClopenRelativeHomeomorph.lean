import Mathlib.Topology.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-! A whole clopen part of the original complement can be re-identified
while fixing all of its other connected components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology Filter

namespace WP.Topology

variable {X : Type*} [TopologicalSpace X] {U : Set X}

private def extendClopenFun (f : U ≃ₜ U) (x : X) : X := by
  classical
  exact if hx : x ∈ U then (f ⟨x,hx⟩).val else x

private theorem extendClopenFun_on (f : U ≃ₜ U) (p : U) :
    extendClopenFun f p.val = (f p).val := by
  classical
  simp only [extendClopenFun,dite_eq_left p.property,Subtype.coe_eta]

private theorem extendClopenFun_off (f : U ≃ₜ U) {x : X} (hx : x ∉ U) :
    extendClopenFun f x = x := by
  classical
  simp only [extendClopenFun,dite_eq_right hx]

private theorem extendClopenFun_continuous (hU : IsClopen U) (f : U ≃ₜ U) :
    Continuous (extendClopenFun f) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p ∈ U
  · let q : U := ⟨p,hp⟩
    apply (hU.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := q)).mp
    have h : extendClopenFun f ∘ (Subtype.val : U → X) = (Subtype.val : U → X) ∘ f :=
      funext (extendClopenFun_on f)
    rw [h]
    exact (continuous_subtype_val.comp f.continuous).continuousAt
  · refine continuous_id.continuousAt.congr ?_
    filter_upwards [hU.isClosed.isOpen_compl.mem_nhds hp] with x hx
    exact (extendClopenFun_off f hx).symm

private theorem extendClopenFun_inv (f : U ≃ₜ U) :
    LeftInverse (extendClopenFun f.symm) (extendClopenFun f) := by
  intro p
  by_cases hp : p ∈ U
  · obtain ⟨q,rfl⟩ : ∃ q : U, q.val = p := ⟨⟨p,hp⟩,rfl⟩
    rw [extendClopenFun_on,extendClopenFun_on,f.symm_apply_apply]
  · rw [extendClopenFun_off f hp,extendClopenFun_off f.symm hp]

/-- A homeomorphism of the clopen original region extends by identity. -/
def extendClopenHomeomorph (hU : IsClopen U) (f : U ≃ₜ U) : X ≃ₜ X where
  toFun := extendClopenFun f
  invFun := extendClopenFun f.symm
  left_inv := extendClopenFun_inv f
  right_inv := by
    intro p
    exact extendClopenFun_inv f.symm p
  continuous_toFun := extendClopenFun_continuous hU f
  continuous_invFun := extendClopenFun_continuous hU f.symm

theorem extendClopenHomeomorph_apply_inside (hU : IsClopen U) (f : U ≃ₜ U) (p : U) :
    extendClopenHomeomorph hU f p.val = (f p).val :=
  extendClopenFun_on f p

theorem extendClopenHomeomorph_apply_outside (hU : IsClopen U) (f : U ≃ₜ U) {p : X} (hp : p ∉ U) :
    extendClopenHomeomorph hU f p = p :=
  extendClopenFun_off f hp

#print axioms extendClopenHomeomorph
#print axioms extendClopenHomeomorph_apply_inside
#print axioms extendClopenHomeomorph_apply_outside

end WP.Topology
