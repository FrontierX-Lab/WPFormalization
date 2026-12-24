import Papers.WP.Proof.Geometry.HorizontalDeckPowers

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]

theorem signed_form_of_horizontal_deck (γ δ : Γ) (P q : ℝ) (hP : P ≠ 0)
    (hγ : (γ : SL(2, ℝ)) = unipotent P ∨ (γ : SL(2, ℝ)) = -unipotent P)
    (hδ : ∀ z : ℍ, (δ : SL(2, ℝ)) • z = q +ᵥ z) :
    (δ : SL(2, ℝ)) = unipotent q ∨ (δ : SL(2, ℝ)) = -unipotent q := by
  have hc := commute_of_horizontal_actions Γ γ δ P q (signed_unipotent_action γ P hγ) hδ
  obtain ⟨t,ht⟩ := signed_unipotent_of_commute_signed γ δ P hP hγ (hc.map Γ.subtype)
  have htq := horizontal_shift_unique δ t q (signed_unipotent_action δ t ht) hδ
  simpa only [htq] using ht

theorem centralizer_iff_zpow_of_horizontal_generator (γ δ : Γ) (P q : ℝ) (hP : P ≠ 0)
    (hγ : (γ : SL(2, ℝ)) = unipotent P ∨ (γ : SL(2, ℝ)) = -unipotent P)
    (hδ : ∀ z : ℍ, (δ : SL(2, ℝ)) • z = q +ᵥ z)
    (hgen : horizontalShifts Γ = AddSubgroup.zmultiples q) (η : Γ) :
    Commute η γ ↔ ∃ n : ℤ, η = δ ^ n := by
  constructor
  · intro hc
    obtain ⟨s,hs⟩ := signed_unipotent_of_commute_signed γ η P hP hγ
      (hc.symm.map Γ.subtype)
    have hη := signed_unipotent_action η s hs
    have hmem : s ∈ horizontalShifts Γ := ⟨η,hη⟩
    rw [hgen,AddSubgroup.mem_zmultiples_iff] at hmem
    obtain ⟨n,hn⟩ := hmem
    have hnr : (n : ℝ) * q = s := by simpa only [zsmul_eq_mul] using hn
    refine ⟨n,horizontal_deck_unique Γ η (δ ^ n) s hη ?_⟩
    intro z
    change (δ : SL(2, ℝ)) ^ n • z = s +ᵥ z
    rw [zpow_horizontal_action _ _ hδ,hnr]
  · rintro ⟨n,rfl⟩
    have hc := commute_of_horizontal_actions Γ δ γ q P hδ (signed_unipotent_action γ P hγ)
    exact hc.zpow_left n

variable [DiscreteTopology Γ]

/-- A positive actual signed parabolic translation has an actual primitive
parabolic root in the original group. Its centralizer is exactly that root's
integer powers, including possible negative SL representatives. -/
theorem exists_positive_parabolic_generator (γ : Γ) (P : ℝ) (hP : 0 < P)
    (hγ : (γ : SL(2, ℝ)) = unipotent P ∨ (γ : SL(2, ℝ)) = -unipotent P) :
    ∃ (δ : Γ) (q : ℝ) (m : ℕ), 0 < q ∧ 0 < m ∧
      ((δ : SL(2, ℝ)) = unipotent q ∨ (δ : SL(2, ℝ)) = -unipotent q) ∧
      (∀ z : ℍ, (δ : SL(2, ℝ)) • z = q +ᵥ z) ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧
      γ = δ ^ m ∧ P = (m : ℝ) * q ∧
      horizontalShifts Γ = AddSubgroup.zmultiples q ∧
      (∀ η : Γ, Commute η γ ↔ ∃ n : ℤ, η = δ ^ n) := by
  have hγact := signed_unipotent_action γ P hγ
  obtain ⟨q,hq,hgen⟩ := horizontalShifts_positive_generator Γ P hP ⟨γ,hγact⟩
  obtain ⟨δ,hδact⟩ := hq.1.1
  have hδform := signed_form_of_horizontal_deck Γ γ δ P q hP.ne' hγ hδact
  have hprimitive := primitive_of_least_horizontal_shift Γ δ q hq hδform
  have hcent := centralizer_iff_zpow_of_horizontal_generator Γ γ δ P q hP.ne' hγ hδact hgen
  obtain ⟨n,hn⟩ := (hcent γ).mp (Commute.refl γ)
  have hpowers (z : ℍ) : (γ : SL(2, ℝ)) • z = ((n : ℝ) * q) +ᵥ z := by
    rw [hn,Subgroup.coe_zpow,zpow_horizontal_action _ _ hδact]
  have he : P = (n : ℝ) * q := horizontal_shift_unique γ P _ hγact hpowers
  have hnpos : 0 < n := by
    have hreal : (0 : ℝ) < n := by nlinarith only [he,hP,hq.1.2]
    exact_mod_cast hreal
  lift n to ℕ using hnpos.le
  have hnNat : 0 < n := by exact_mod_cast hnpos
  refine ⟨δ,q,n,hq.1.2,hnNat,hδform,hδact,hprimitive,?_,?_,hgen,hcent⟩
  · simpa only [zpow_natCast] using hn
  · simpa only [Int.cast_natCast] using he

end WP.Geometry.HyperbolicCusps
