import Papers.WP.Proof.Local.GenuineCutModuli.ActualSimultaneousChamberLifts

/-! The whole-plane action equivalence needed by the native chamber Euler theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

universe u
variable {S : QuotientSurface.{u}} {M : Set S.Point} {U V : Set ℍ}
    {D E : Subgroup SL(2, ℝ)} {F G : ℍ ≃ₜ ℍ}

private theorem equivariant_elements (hc : S.domain = univ)
    (L : ChamberLift S M D F U) (R : ChamberLift S M E G U) (a : D) :
    ∃ b : E, ∀ x : ℍ, G.symm (F (a • x)) = b • G.symm (F x) := by
  obtain ⟨d,hm,hd⟩ := L.acts a
  obtain ⟨x,hx⟩ := L.connected.nonempty
  obtain ⟨b,hb⟩ := (R.overlap hc d hx (hm hx)).2
  refine ⟨b,fun y => G.injective ?_⟩
  rw [G.apply_symm_apply,hb,G.apply_symm_apply,hd]

theorem actual_chamber_marking_equiv [IsCancelSMul D ℍ] [IsCancelSMul E ℍ]
    (hc : S.domain = univ) (L : realizesChamber S M D) (R : realizesChamber S M E) :
    ∃ (H : ℍ ≃ₜ ℍ) (e : D ≃* E), ∀ a : D, ∀ x : ℍ, H (a • x) = e a • H x := by
  obtain ⟨F,G,W,hF,hG⟩ := common_chamber_realization hc L R
  let H := F.trans G.symm
  choose f hf using equivariant_elements hc hF hG
  have he (a : D) (x : ℍ) : H (a • x) = f a • H x := hf a x
  have hin : Injective f := by
    intro a b h
    obtain ⟨x,_⟩ := hF.connected.nonempty
    have hx : a • x = b • x := H.injective (by rw [he,he,h])
    exact IsCancelSMul.right_cancel a b x hx
  have hsur : Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := equivariant_elements hc hG hF b
    obtain ⟨x,_⟩ := hF.connected.nonempty
    refine ⟨a,IsCancelSMul.right_cancel _ _ (H x) ?_⟩
    rw [← he]
    apply H.symm.injective
    rw [H.symm_apply_apply]
    have hb : H.symm (b • H x) = a • H.symm (H x) := ha _
    rw [hb,H.symm_apply_apply]
  refine ⟨H,{ Equiv.ofBijective f ⟨hin,hsur⟩ with map_mul' := ?_ },he⟩
  intro a b
  obtain ⟨x,_⟩ := hF.connected.nonempty
  change f (a * b) = f a * f b
  apply IsCancelSMul.right_cancel _ _ (H x)
  rw [← he,mul_smul,he,he,mul_smul]

end WP.V5.GenuineChildCut
