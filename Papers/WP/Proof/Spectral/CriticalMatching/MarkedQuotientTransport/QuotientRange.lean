import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedQuotientTransport
open Set

/-- The actual map to the image of a given open subset. -/
def imageProjection {X Y : Type*} (q : X → Y) (U : Set X) : U → q '' U :=
  fun x => ⟨q x.val,⟨x.val,x.property,rfl⟩⟩

theorem imageProjection_open_quotient {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (q : X → Y)
    (hq : IsOpenQuotientMap q) (U : Set X) (hU : IsOpen U) :
    IsOpenQuotientMap (imageProjection q U) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  · exact (hq.continuous.comp continuous_subtype_val).subtype_mk _
  · exact (hq.isOpenMap.comp hU.isOpenEmbedding_subtypeVal.isOpenMap).codRestrict _

/-- A genuine open map with exactly the same quotient fibres induces a genuine
homeomorphism of the two quotient images, with the original projection triangle.
No quotient identification is assumed as an extra field. -/
theorem quotient_image_homeomorph {X Y X' Y' : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y']
    (q : X → X') (r : Y → Y')
    (hq : IsOpenQuotientMap q) (hr : IsOpenQuotientMap r)
    (U : Set X) (hU : IsOpen U) (φ : X → Y)
    (hφ : Topology.IsOpenEmbedding (fun x : U => φ x.val))
    (hf : ∀ x y : U, q x.val=q y.val ↔ r (φ x.val)=r (φ y.val)) :
    ∃ e : (q '' U) ≃ₜ (r '' (φ '' U)),
      ∀ x : U, (e (imageProjection q U x)).val = r (φ x.val) := by
  let q₀ := imageProjection q U
  let q₁ : U → r '' (φ '' U) := fun x =>
    ⟨r (φ x.val),⟨φ x.val,⟨x.val,x.property,rfl⟩,rfl⟩⟩
  have h₀ : IsOpenQuotientMap q₀ := imageProjection_open_quotient q hq U hU
  have h₁ : IsOpenQuotientMap q₁ := by
    refine ⟨?_,?_,?_⟩
    · rintro ⟨y,z,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    · exact (hr.continuous.comp hφ.continuous).subtype_mk _
    · exact (hr.isOpenMap.comp hφ.isOpenMap).codRestrict _
  let hker : Quotient (Setoid.ker q₀) ≃ₜ Quotient (Setoid.ker q₁) :=
    Homeomorph.Quotient.congrRight (fun x y => by
      change q₀ x=q₀ y ↔ q₁ x=q₁ y
      constructor
      · intro he
        exact Subtype.ext ((hf x y).mp (congrArg Subtype.val he))
      · intro he
        exact Subtype.ext ((hf x y).mpr (congrArg Subtype.val he)))
  let c₀ : C(U,q '' U) := ⟨q₀,h₀.continuous⟩
  let c₁ : C(U,r '' (φ '' U)) := ⟨q₁,h₁.continuous⟩
  have hc₀ : Topology.IsQuotientMap c₀ := h₀.isQuotientMap
  have hc₁ : Topology.IsQuotientMap c₁ := h₁.isQuotientMap
  let e := hc₀.homeomorph.symm.trans (hker.trans hc₁.homeomorph)
  refine ⟨e,?_⟩
  intro x
  have hbase : hc₀.homeomorph (Quotient.mk (Setoid.ker q₀) x)=q₀ x := rfl
  change (hc₁.homeomorph (hker (hc₀.homeomorph.symm (q₀ x)))).val = _
  rw [←hbase,hc₀.homeomorph.symm_apply_apply]
  rfl

end WP.V5.Stage1.MarkedQuotientTransport
