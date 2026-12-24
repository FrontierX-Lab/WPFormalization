import Papers.WP.Proof.Geometry.ParabolicFrame

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicModel.Axial.AxisClassification
open HyperbolicMargulis HyperbolicCollar

/-- Every actual nonidentity parabolic deck element has a primitive parabolic
root and a cyclic centralizer. The actual conjugating SL frame and signed
horizontal translation are constructed from its trace, with no parabolic
normal form or cusp model supplied as a premise. -/
theorem exists_actual_parabolic_cusp_frame (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hne : γ ≠ 1)
    (hpar : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) :
    ∃ (P : SL(2, ℝ)) (δ : Γ) (q : ℝ) (m : ℕ), q ≠ 0 ∧ 0 < m ∧
      (inFrame P δ = unipotent q ∨ inFrame P δ = -unipotent q) ∧
      (∀ z : ℍ, (δ : SL(2, ℝ)) • (P • z) = P • (q +ᵥ z)) ∧
      |Matrix.trace (δ : SL(2, ℝ)).val| = 2 ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧ γ = δ ^ m ∧
      (∀ η : Γ, Commute η γ ↔ ∃ n : ℤ, η = δ ^ n) := by
  obtain ⟨P,s,hform⟩ := exists_signed_unipotent_frame γ hpar
  let Γ' := conjugatedGroup Γ P
  let : DiscreteTopology Γ' := conjugatedGroup_discrete Γ P
  let : IsCancelSMul Γ' ℍ := conjugatedGroup_free Γ P
  let e : Γ ≃* Γ' := toFrameEquiv Γ P
  let γ' : Γ' := e γ
  have hγne : γ' ≠ 1 := by
    intro he
    apply hne
    apply e.injective
    simpa only [map_one] using he
  have hγform : (γ' : SL(2, ℝ)) = unipotent s ∨
      (γ' : SL(2, ℝ)) = -unipotent s := hform
  obtain ⟨δ',q,m,hq,hm,hδform,hδact,hprim,hroot,_,hcent⟩ :=
    exists_signed_parabolic_root Γ' γ' s hγne hγform
  let δ : Γ := e.symm δ'
  have hδmap : e δ = δ' := e.apply_symm_apply δ'
  refine ⟨P,δ,q,m,hq,hm,?_,?_,?_,?_,?_,?_⟩
  · change ((e δ : Γ') : SL(2, ℝ)) = unipotent q ∨
      ((e δ : Γ') : SL(2, ℝ)) = -unipotent q
    rwa [hδmap]
  · intro z
    change (((toFrameEquiv Γ P).symm δ' : Γ) : SL(2, ℝ)) • (P • z) = _
    rw [original_action_in_frame,hδact]
  · change |Matrix.trace (P * (δ' : SL(2, ℝ)) * P⁻¹).val| = 2
    rw [HyperbolicModel.Axial.trace_conjugate]
    exact signed_unipotent_abs_trace δ' q hδform
  · intro η k hk he
    apply hprim (e η) k hk
    rw [← map_pow,he,hδmap]
  · apply e.injective
    rw [map_pow,hδmap]
    exact hroot
  · intro η
    constructor
    · intro hc
      obtain ⟨n,hn⟩ := (hcent (e η)).mp (hc.map e.toMonoidHom)
      refine ⟨n,e.injective ?_⟩
      rw [map_zpow,hδmap]
      exact hn
    · rintro ⟨n,rfl⟩
      have hc := (hcent (δ' ^ n)).mpr ⟨n,rfl⟩
      change δ ^ n * γ = γ * δ ^ n
      apply e.injective
      simpa only [map_mul,map_zpow,hδmap] using hc.eq

/-- Primitive parabolic roots and their complete centralizers on the same
original actual deck group, retaining only its normal geometric premises. -/
theorem exists_actual_parabolic_root (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hne : γ ≠ 1)
    (hpar : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) :
    ∃ (δ : Γ) (m : ℕ), 0 < m ∧ γ = δ ^ m ∧
      |Matrix.trace (δ : SL(2, ℝ)).val| = 2 ∧
      (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ δ) ∧
      (∀ η : Γ, Commute η γ ↔ ∃ n : ℤ, η = δ ^ n) := by
  obtain ⟨_,δ,_,m,_,hm,_,_,hδ,hprim,hroot,hcent⟩ :=
    exists_actual_parabolic_cusp_frame Γ γ hne hpar
  exact ⟨δ,m,hm,hroot,hδ,hprim,hcent⟩

end WP.Geometry.HyperbolicCusps
