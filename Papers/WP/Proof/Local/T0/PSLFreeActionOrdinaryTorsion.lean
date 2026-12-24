import Papers.WP.Proof.Local.T0.PSLActionGeometry

/-! Ordinary torsion freeness suffices for the ACTUAL PSL action. The
hypothesis excludes nonidentity finite-order elements; it does not assume
injectivity of every power map in the noncommutative subgroup. -/
noncomputable section
open scoped UpperHalfPlane
namespace WP.V5.RootedHolonomy

theorem eq_one_of_fixed_of_discrete_no_finite_order
    (Γ : Subgroup G) [DiscreteTopology Γ]
    (hTF : ∀ γ : Γ, IsOfFinOrder γ → γ = 1)
    (γ : Γ) (z : ℍ) (hfix : γ • z = z) : γ = 1 := by
  let S := MulAction.stabilizer Γ z
  have hS : (S : Set Γ).Finite := ProperlyDiscontinuousSMul.finite_stabilizer (Γ := Γ) z
  let : Finite S := hS
  let a : S := ⟨γ, hfix⟩
  have hfin : IsOfFinOrder γ := S.subtype.isOfFinOrder (isOfFinOrder_of_finite a)
  exact hTF γ hfin

theorem isCancelSMul_of_discrete_no_finite_order
    (Γ : Subgroup G) [DiscreteTopology Γ]
    (hTF : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) : IsCancelSMul Γ ℍ := by
  rw [isCancelSMul_iff_eq_one_of_smul_eq]
  exact eq_one_of_fixed_of_discrete_no_finite_order Γ hTF

/-- The same ordinary condition expressed in the AMBIENT actual PSL group. -/
theorem isCancelSMul_of_discrete_ordinary_torsionFree
    (Γ : Subgroup G) [DiscreteTopology Γ]
    (hTF : ∀ γ : G, γ ∈ Γ → IsOfFinOrder γ → γ = 1) : IsCancelSMul Γ ℍ := by
  apply isCancelSMul_of_discrete_no_finite_order Γ
  intro γ hγ
  apply Subtype.ext
  exact hTF γ γ.property (Γ.subtype.isOfFinOrder hγ)

end WP.V5.RootedHolonomy
