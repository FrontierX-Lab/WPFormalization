import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorCatalogue

/-! The original interior short-curve catalogue is recovered from the
ambient quotient with no additional lift or multiplicity choices. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "U" => cutComponent Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Ω" => ambientComponentImage Δ F z

/-- Every ambient class wholly inside the original physical open piece
has a native class on that same original cut quotient. -/
theorem exists_interiorCutPrimitiveImage_eq_of_trace_subset
    (c : Classes.Primitive Δ) (hc : Classes.trace Δ c ⊆ Ω) :
    ∃ v : InteriorCutPrimitive Δ F z, interiorCutPrimitiveImage Δ F z hz v = c := by
  let u := Classes.representative Δ c
  obtain ⟨a,v,_,_,hv,hDeck⟩ := exists_interior_cut_axis_of_ambient_trace Δ F z c hc
  have hNotBoundary : ¬ Classes.trace Γ (Classes.classOf Γ v) ⊆ frontier (imageDomain Γ C) := by
    intro h
    have h0 : OrbitSurface.projection Γ (v.axis 0) ∈ frontier (imageDomain Γ C) := h (by
      rw [Classes.trace_classOf]
      exact ⟨v.axis 0,mem_range_self 0,rfl⟩)
    change v.axis 0 ∈ OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C) at h0
    rw [preimage_frontier Γ C (pieceDomain_invariant Δ F z),frontier] at h0
    exact h0.2 ((pieceDomain_interior_eq_component Δ F z hz).symm ▸ hv (mem_range_self 0))
  let k : InteriorCutPrimitive Δ F z := ⟨Classes.classOf Γ v,hNotBoundary⟩
  refine ⟨k,?_⟩
  let w := Classes.representative Γ k.val
  let hw := interiorCutPrimitive_axis_subset Δ F z hz k
  let J : DeckGroup Γ →* DeckGroup Δ :=
    (deckEquiv Δ).toMonoidHom.comp ((Subgroup.inclusion (pieceGroup_le Δ F z)).comp
      (deckEquiv Γ).symm.toMonoidHom)
  have hp (v' : PrimitiveAxis (DeckGroup Γ) univ) (hv' : range v'.axis ⊆ U) :
      J v'.deck = (promoteInteriorCutAxis Δ F z v' hv').deck := by
    apply (deckEquiv Δ).symm.injective
    apply Subtype.ext
    rw [promoteInteriorCutAxis_deck_value Δ F z v' hv']
    simp only [J,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
    rfl
  have hEq : Classes.classOf Γ w = Classes.classOf Γ v :=
    Classes.class_representative Γ k.val
  obtain ⟨d,hd⟩ := (Classes.class_eq_iff Γ w v).mp hEq
  change Classes.classOf Δ (promoteInteriorCutAxis Δ F z w hw) = c
  calc
    _ = Classes.classOf Δ (promoteInteriorCutAxis Δ F z v hv) := by
      apply (Classes.class_eq_iff Δ _ _).mpr
      refine ⟨J d,?_⟩
      rcases hd with hd | hd
      · exact Or.inl (by simpa only [map_mul,map_inv,hp w hw,hp v hv] using congrArg J hd)
      · exact Or.inr (by simpa only [map_mul,map_inv,hp w hw,hp v hv] using congrArg J hd)
    _ = c := by
      rw [← Classes.class_representative Δ c]
      symm
      apply (Classes.class_eq_iff Δ _ _).mpr
      refine ⟨deckEquiv Δ a, Or.inl ?_⟩
      apply (deckEquiv Δ).symm.injective
      apply Subtype.ext
      rw [promoteInteriorCutAxis_deck_value Δ F z v hv,hDeck]
      simp only [map_mul,map_inv,MulEquiv.symm_apply_apply,Subgroup.coe_mul,Subgroup.coe_inv]

/-- The exact original physical open image gives all and only native
interior primitive classes, with a unique native class per ambient trace. -/
def interiorCutPrimitiveEquiv :
    InteriorCutPrimitive Δ F z ≃ {c : Classes.Primitive Δ // Classes.trace Δ c ⊆ Ω} :=
  Equiv.ofBijective
    (fun v => ⟨interiorCutPrimitiveImage Δ F z hz v,
      interiorCutPrimitiveImage_trace_subset Δ F z hz v⟩)
    ⟨fun v w h => interiorCutPrimitiveImage_injective Δ F z hz (congrArg Subtype.val h),
      fun c => by
        obtain ⟨v,hv⟩ := exists_interiorCutPrimitiveImage_eq_of_trace_subset Δ F z hz c.val c.property
        exact ⟨v,Subtype.ext hv⟩⟩

theorem interiorCutPrimitiveEquiv_length (c : InteriorCutPrimitive Δ F z) :
    Classes.length Δ (interiorCutPrimitiveEquiv Δ F z hz c).val = Classes.length Γ c.val :=
  interiorCutPrimitiveImage_length Δ F z hz c

end WP.Geometry.HyperbolicModel.FiniteCut
