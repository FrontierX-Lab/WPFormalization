import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set

namespace WP.Geometry.HyperbolicCollar

/-- The same actual subgroup in the frame `P`: `B` belongs precisely when
`P B P⁻¹` belongs to the original subgroup. -/
def conjugatedGroup (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) : Subgroup SL(2, ℝ) :=
  Γ.comap (MulAut.conj P).toMonoidHom

theorem mem_conjugatedGroup (Γ : Subgroup SL(2, ℝ)) (P B : SL(2, ℝ)) :
    B ∈ conjugatedGroup Γ P ↔ P * B * P⁻¹ ∈ Γ := Iff.rfl

def conjugatedGroupToOriginal (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ))
    (B : conjugatedGroup Γ P) : Γ := ⟨P * B * P⁻¹, B.property⟩

theorem conjugatedGroupToOriginal_injective (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) :
    Function.Injective (conjugatedGroupToOriginal Γ P) := by
  intro B C h
  apply Subtype.ext
  apply (MulAut.conj P).injective
  exact congrArg Subtype.val h

theorem conjugatedGroupToOriginal_continuous (Γ : Subgroup SL(2, ℝ)) (P : SL(2, ℝ)) :
    Continuous (conjugatedGroupToOriginal Γ P) := by
  apply continuous_induced_rng.mpr
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem conjugatedGroup_discrete (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (P : SL(2, ℝ)) : DiscreteTopology (conjugatedGroup Γ P) :=
  DiscreteTopology.of_continuous_injective (conjugatedGroupToOriginal_continuous Γ P)
    (conjugatedGroupToOriginal_injective Γ P)

theorem conjugatedGroup_free (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) : IsCancelSMul (conjugatedGroup Γ P) ℍ := by
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro B z hz
  change (B : SL(2, ℝ)) • z = z at hz
  have hfixed : conjugatedGroupToOriginal Γ P B • (P • z) = P • z := by
    change (P * (B : SL(2, ℝ)) * P⁻¹) • (P • z) = P • z
    simpa only [mul_smul, inv_smul_smul] using congrArg (fun z : ℍ => P • z) hz
  have he := IsCancelSMul.eq_one_of_smul hfixed
  apply Subtype.ext
  have hv := congrArg (fun γ : Γ => (γ : SL(2, ℝ))) he
  change P * (B : SL(2, ℝ)) * P⁻¹ = 1 at hv
  calc
    (B : SL(2, ℝ)) = P⁻¹ * (P * B * P⁻¹) * P := by group
    _ = 1 := by rw [hv]; group

end WP.Geometry.HyperbolicCollar
