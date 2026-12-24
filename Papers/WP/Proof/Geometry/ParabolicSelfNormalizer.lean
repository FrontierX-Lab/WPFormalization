import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.ParabolicNormalizer

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification
open HyperbolicMargulis HyperbolicThin

/-- An upper triangular real parabolic SL matrix is an actual signed
horizontal unipotent, including the negative trace representative. -/
theorem signed_unipotent_of_upper_parabolic (A : SL(2, ℝ))
    (hc : A 1 0 = 0) (ht : |Matrix.trace A.val| = 2) :
    ∃ t : ℝ, A = unipotent t ∨ A = -unipotent t := by
  have hdet : A 0 0 * A 1 1 = 1 := by
    simpa only [Matrix.det_fin_two, hc, mul_zero, sub_zero] using A.det_coe
  have htrace : |A 0 0 + A 1 1| = 2 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using ht
  have hsquare : (A 0 0 + A 1 1)^2 = 4 := by
    nlinarith [sq_abs (A 0 0 + A 1 1)]
  have ha : A 0 0 = A 1 1 := by nlinarith [sq_nonneg (A 0 0 - A 1 1)]
  apply signed_unipotent_of_commute 1 (by norm_num) A
  apply Subtype.ext
  change (unipotent 1).val * A.val = A.val * (unipotent 1).val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two, hc, ha, add_comm]

/-- In a discrete free actual deck group, an element conjugating a
nontrivial horizontal parabolic to a commuting one is itself horizontal.
Hyperbolic dilation is excluded by actual discreteness, not a cusp hypothesis. -/
theorem horizontal_of_commute_conjugate (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a γ : Γ) (q : ℝ) (hq : q ≠ 0)
    (hγ : (γ : SL(2, ℝ)) = unipotent q ∨ (γ : SL(2, ℝ)) = -unipotent q)
    (hcomm : Commute γ (a * γ * a⁻¹)) :
    ∃ t : ℝ, (a : SL(2, ℝ)) = unipotent t ∨ (a : SL(2, ℝ)) = -unipotent t := by
  have hγne : γ ≠ 1 := by
    intro he
    have heq := signed_unipotent_action γ q hγ UpperHalfPlane.I
    rw [he] at heq
    have hr := congrArg UpperHalfPlane.re heq
    simp only [Subgroup.coe_one, one_smul, UpperHalfPlane.vadd_re,
      UpperHalfPlane.I_re, add_zero] at hr
    exact hq hr.symm
  have htγ := signed_unipotent_abs_trace γ q hγ
  have hca : Commute (unipotent q)
      ((a : SL(2, ℝ)) * unipotent q * (a : SL(2, ℝ))⁻¹) := by
    have h := hcomm.map Γ.subtype
    change Commute (γ : SL(2, ℝ))
      ((a : SL(2, ℝ)) * (γ : SL(2, ℝ)) * (a : SL(2, ℝ))⁻¹) at h
    rcases hγ with he | he
    · rwa [he] at h
    · rw [he] at h
      simpa only [neg_neg, mul_neg, neg_mul] using h.neg_left.neg_right
  have hc := lower_entry_zero_of_commute_unipotent_conjugate a q hq hca
  have ht : |Matrix.trace (a : SL(2, ℝ)).val| = 2 := by
    have hle := abs_trace_ge_two_of_mem Γ a a.property
    apply le_antisymm _ hle
    by_contra hh
    exact not_commute_conjugate_parabolic_hyperbolic Γ a γ
      (lt_of_not_ge hh) htγ hγne hcomm
  exact signed_unipotent_of_upper_parabolic a hc ht

/-- The full centralizer of a primitive actual parabolic is precisely its
integer powers; primitive roots are constructed by the preceding package. -/
theorem primitive_parabolic_centralizer (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ) (a : Γ) :
    Commute a γ ↔ ∃ n : ℤ, a = γ ^ n := by
  obtain ⟨δ,m,hm,hroot,_,_,hcent⟩ := exists_actual_parabolic_root Γ γ hγne ht
  have hmone : m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    exact hprim δ m hm2 hroot.symm
  have hδ : δ = γ := by simpa only [hmone, pow_one] using hroot.symm
  simpa only [hδ] using hcent a

/-- The normalizer of the commuting class of a nonidentity actual parabolic
already commutes with it. This uses the constructed real normal form and
actual discrete group, including both central signs. -/
theorem commute_of_commute_conjugate_parabolic (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hc : Commute γ (a * γ * a⁻¹)) : Commute a γ := by
  obtain ⟨P,q,hqform⟩ := exists_signed_unipotent_frame γ ht
  let Γ' := HyperbolicCollar.conjugatedGroup Γ P
  let : DiscreteTopology Γ' := HyperbolicCollar.conjugatedGroup_discrete Γ P
  let : IsCancelSMul Γ' ℍ := HyperbolicCollar.conjugatedGroup_free Γ P
  let e : Γ ≃* Γ' := toFrameEquiv Γ P
  have hne : e γ ≠ 1 := by
    intro he
    exact hγne (e.injective (by simpa using he))
  have hform : ((e γ : Γ') : SL(2, ℝ)) = unipotent q ∨
      ((e γ : Γ') : SL(2, ℝ)) = -unipotent q := hqform
  have hq : q ≠ 0 := signed_parameter_ne_zero Γ' (e γ) q hne hform
  have hc' : Commute (e γ) (e a * e γ * (e a)⁻¹) := by
    change e γ * (e a * e γ * (e a)⁻¹) = (e a * e γ * (e a)⁻¹) * e γ
    simpa only [map_mul, map_inv] using congrArg e hc.eq
  obtain ⟨t,htform⟩ := horizontal_of_commute_conjugate Γ' (e a) (e γ) q hq hform hc'
  have hcomm := commute_of_horizontal_actions Γ' (e a) (e γ) t q
    (signed_unipotent_action (e a) t htform) (signed_unipotent_action (e γ) q hform)
  change a * γ = γ * a
  apply e.injective
  simpa only [map_mul] using hcomm.eq

end WP.Geometry.HyperbolicCusps
