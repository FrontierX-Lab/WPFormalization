import Papers.WP.Proof.Local.Representation.QuotientArea

/-! A literal subgroup of the actual PSL deck group is another actual
surface group. Its quotient may have infinite area. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Topology
namespace WP.V5.Local.CosetUnfolding
open WP.V5.Local WP.V5.Local.Representation
variable (Gamma : SurfaceGroup) (H : Subgroup (Deck Gamma))

def subgroupPSL : Subgroup PSL2 := H.map Gamma.val.group.subtype

lemma subgroupPSL_le : subgroupPSL Gamma H ≤ Gamma.val.group := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp ha
  exact b.property

lemma subgroupPSL_discrete : DiscreteTopology (subgroupPSL Gamma H) :=
  DiscreteTopology.of_subset (s := (Gamma.val.group : Set PSL2)) Gamma.property.1 (subgroupPSL_le Gamma H)

lemma subgroupPSL_torsionFree : TorsionFree (subgroupPSL Gamma H) := by
  intro a m hm hp
  let b : Deck Gamma := ⟨a.val,subgroupPSL_le Gamma H a.property⟩
  have hb : b^m = 1 := Subtype.ext (congrArg (fun c : subgroupPSL Gamma H => c.val) hp)
  exact Subtype.ext (congrArg (fun c : Deck Gamma => c.val) (Gamma.property.2 b m hm hb))

def subgroupSurface : SurfaceGroup := by
  let := subgroupPSL_discrete Gamma H
  exact ⟨⟨{toSubgroup := subgroupPSL Gamma H, isClosed' := Subgroup.isClosed_of_discreteTopology}⟩,
    subgroupPSL_discrete Gamma H,subgroupPSL_torsionFree Gamma H⟩

@[simp] theorem subgroupSurface_group : (subgroupSurface Gamma H).val.group = subgroupPSL Gamma H := rfl

def subgroupDeckEquiv : H ≃* Deck (subgroupSurface Gamma H) :=
  H.equivMapOfInjective Gamma.val.group.subtype Subtype.val_injective

@[simp] theorem subgroupDeckEquiv_val (a : H) :
    (subgroupDeckEquiv Gamma H a : PSL2) = ((a : Deck Gamma) : PSL2) := rfl

end WP.V5.Local.CosetUnfolding
