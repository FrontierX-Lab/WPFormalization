import Papers.WP.Proof.Local.Representation.FrameRooting

/-! Actual conjugate deck groups. No measurable group-family assumption and
no source-specific field is introduced. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
namespace WP.V5.Local.FrameConjugacy
open WP.V5.Local WP.V5.Local.Representation
variable (Gamma Delta : SurfaceGroup) (q : PSL2)
  (hgroup : Gamma.val.group.map (MulAut.conj q).toMonoidHom = Delta.val.group)

def deckEquiv : Deck Gamma ≃* Deck Delta :=
  (Gamma.val.group.equivMapOfInjective (MulAut.conj q).toMonoidHom
    (MulAut.conj q).injective).trans (MulEquiv.subgroupCongr hgroup)

@[simp] theorem deckEquiv_val (a : Deck Gamma) :
    (deckEquiv Gamma Delta q hgroup a : PSL2) = q * (a : PSL2) * q⁻¹ := rfl

theorem deckEquiv_symm_mul (a : Deck Delta) :
    q * ( (deckEquiv Gamma Delta q hgroup).symm a : PSL2) = (a : PSL2) * q := by
  have he := congrArg (fun b : Deck Delta => (b : PSL2) * q)
    ((deckEquiv Gamma Delta q hgroup).apply_symm_apply a)
  simpa only [deckEquiv_val,mul_assoc,inv_mul_cancel,mul_one] using he

end WP.V5.Local.FrameConjugacy
