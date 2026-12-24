import Papers.WP.Proof.Geometry.ParabolicPositiveGenerator

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

theorem signed_parameter_ne_zero (γ : Γ) (s : ℝ) (hne : γ ≠ 1)
    (hγ : (γ : SL(2, ℝ)) = unipotent s ∨ (γ : SL(2, ℝ)) = -unipotent s) : s ≠ 0 := by
  intro hs
  apply hne
  apply IsCancelSMul.right_cancel _ _ UpperHalfPlane.I
  change (γ : SL(2, ℝ)) • UpperHalfPlane.I = (1 : SL(2, ℝ)) • UpperHalfPlane.I
  rw [signed_unipotent_action _ _ hγ,hs]
  simp

theorem primitive_inverse {G : Type*} [Group G] (δ : G)
    (hp : ∀ η : G, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ) :
    ∀ η : G, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ δ⁻¹ := by
  intro η m hm he
  apply hp η⁻¹ m hm
  rw [inv_pow,he,inv_inv]

variable [DiscreteTopology Γ]

/-- Every nonidentity signed horizontal parabolic has a true primitive
parabolic root. Both signs of the SL trace and both directions of the
horizontal translation are covered. -/
theorem exists_signed_parabolic_root (γ : Γ) (s : ℝ) (hne : γ ≠ 1)
    (hγ : (γ : SL(2, ℝ)) = unipotent s ∨ (γ : SL(2, ℝ)) = -unipotent s) :
    ∃ (δ : Γ) (q : ℝ) (m : ℕ), q ≠ 0 ∧ 0 < m ∧
      ((δ : SL(2, ℝ)) = unipotent q ∨ (δ : SL(2, ℝ)) = -unipotent q) ∧
      (∀ z : ℍ, (δ : SL(2, ℝ)) • z = q +ᵥ z) ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧
      γ = δ ^ m ∧ s = (m : ℝ) * q ∧
      (∀ η : Γ, Commute η γ ↔ ∃ n : ℤ, η = δ ^ n) := by
  have hs := signed_parameter_ne_zero Γ γ s hne hγ
  rcases lt_or_gt_of_ne hs with hsneg | hspos
  · have hinvact := inv_horizontal_action γ s (signed_unipotent_action γ s hγ)
    have hinvform := signed_form_of_horizontal_deck Γ γ γ⁻¹ s (-s) hs hγ hinvact
    obtain ⟨δ,q,m,hq,hm,hδ,hδact,hprim,hroot,hparam,_,hcent⟩ :=
      exists_positive_parabolic_generator Γ γ⁻¹ (-s) (neg_pos.mpr hsneg) hinvform
    have hdInvAct := inv_horizontal_action δ q hδact
    have hdInvForm := signed_form_of_horizontal_deck Γ δ δ⁻¹ q (-q) hq.ne' hδ hdInvAct
    refine ⟨δ⁻¹,-q,m,neg_ne_zero.mpr hq.ne',hm,hdInvForm,hdInvAct,
      primitive_inverse δ hprim,?_,?_,?_⟩
    · have he := congrArg Inv.inv hroot
      simpa only [inv_inv,inv_pow] using he
    · linarith
    · intro η
      constructor
      · intro hc
        obtain ⟨n,hn⟩ := (hcent η).mp hc.inv_right
        refine ⟨-n,?_⟩
        simpa only [inv_zpow,zpow_neg,inv_inv] using hn
      · rintro ⟨n,rfl⟩
        have hc := (hcent (δ ^ (-n))).mpr ⟨-n,rfl⟩
        have h := hc.inv_right
        simpa only [inv_inv,inv_zpow,zpow_neg] using h
  · obtain ⟨δ,q,m,hq,hm,hδ,hδact,hprim,hroot,hparam,_,hcent⟩ :=
      exists_positive_parabolic_generator Γ γ s hspos hγ
    exact ⟨δ,q,m,hq.ne',hm,hδ,hδact,hprim,hroot,hparam,hcent⟩

end WP.Geometry.HyperbolicCusps
