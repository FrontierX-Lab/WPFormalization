import Papers.WP.Proof.Geometry.ActualParabolicRoot

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification

/-- Every nonzero actual horizontal translation, with either SL sign,
generates a free cyclic action on ℍ. No ambient discrete group is required. -/
theorem horizontal_cyclic_free (A : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hA : ∀ z : ℍ, A • z = q +ᵥ z) : IsCancelSMul (Subgroup.zpowers A) ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro γ z hz
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
  change (γ : SL(2, ℝ)) • z = z at hz
  rw [← hn,zpow_horizontal_action _ _ hA] at hz
  have hprod : (n : ℝ) * q = 0 :=
    UpperHalfPlane.vadd_left_injective z (by simpa using hz)
  have hn0 : n = 0 := by
    exact_mod_cast (mul_eq_zero.mp hprod).resolve_right hq
  apply Subtype.ext
  simpa only [hn0,zpow_zero,Subgroup.coe_one] using hn.symm

/-- An actual open identity neighborhood in the inherited matrix topology
proves discreteness of the signed parabolic cyclic group. -/
theorem horizontal_cyclic_discrete (A : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hA : ∀ z : ℍ, A • z = q +ᵥ z) : DiscreteTopology (Subgroup.zpowers A) := by
  let shift : Subgroup.zpowers A → ℝ := fun γ =>
    ((γ : SL(2, ℝ)) • UpperHalfPlane.I).re
  have hc : Continuous shift := UpperHalfPlane.continuous_re.comp (by fun_prop)
  have he : shift ⁻¹' Ioo (-|q|) |q| = {1} := by
    ext γ
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp γ.property
    have hs : shift γ = (n : ℝ) * q := by
      dsimp [shift]
      rw [← hn,zpow_horizontal_action _ _ hA]
      simp only [UpperHalfPlane.vadd_re,UpperHalfPlane.I_re,add_zero]
    constructor
    · intro hγ
      change -|q| < shift γ ∧ shift γ < |q| at hγ
      rw [hs] at hγ
      have hnsmall : |(n : ℝ)| < 1 := (mul_lt_mul_iff_right₀ (abs_pos.mpr hq)).mp
        (by simpa only [one_mul,mul_one,abs_mul,mul_comm] using (abs_lt.mpr hγ))
      have hbounds := abs_lt.mp hnsmall
      have hlo : (-1 : ℤ) < n := by exact_mod_cast hbounds.1
      have hhi : n < (1 : ℤ) := by exact_mod_cast hbounds.2
      have hn0 : n = 0 := by omega
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      simpa only [hn0,zpow_zero,Subgroup.coe_one] using hn.symm
    · rintro rfl
      change -|q| < shift 1 ∧ shift 1 < |q|
      simp only [shift,Subgroup.coe_one,one_smul,UpperHalfPlane.I_re,neg_lt_zero]
      exact ⟨abs_pos.mpr hq,abs_pos.mpr hq⟩
  apply discreteTopology_of_isOpen_singleton_one
  rw [← he]
  exact isOpen_Ioo.preimage hc

end WP.Geometry.HyperbolicCusps
