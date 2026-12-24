import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFiniteNullFans

/-! In an actual retained cusp the quotient base-side count is exactly
the number of positive original contacts in one physical half-open period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Each original positive contact starts precisely one representative
base side in the same physical cusp period. -/
theorem actual_origin_null_fan_period_sides_equiv_contacts (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hr : 0 < r)
    (hNe : (actualOriginNullContactAbscissas Γ P Q r).Nonempty) :
    let E := actualOriginNullContactAbscissas Γ P Q r
    let F : Set (ℝ × ℝ) := {v | v.1 ∈ E ∧ v.2 ∈ E ∧ v.1 < v.2 ∧
      (∀ c ∈ E, ¬ (v.1 < c ∧ c < v.2)) ∧ v.1 ∈ Ico (0 : ℝ) 1}
    ∃ e : ↥F ≃ ↥(E ∩ Ico (0 : ℝ) 1), ∀ u : F, (e u).val = u.val.1 := by
  intro E F
  let V := E ∩ Ico (0 : ℝ) 1
  let start (v : F) : V := ⟨v.val.1,v.property.1,v.property.2.2.2.2⟩
  have hInj : Function.Injective start := by
    intro v w hvw
    have h₁ : v.val.1 = w.val.1 := congrArg Subtype.val hvw
    have h₂ : v.val.2 = w.val.2 := by
      rcases lt_trichotomy v.val.2 w.val.2 with h | h | h
      · exact (w.property.2.2.2.1 v.val.2 v.property.2.1
          ⟨h₁ ▸ v.property.2.2.1,h⟩).elim
      · exact h
      · exact (v.property.2.2.2.1 w.val.2 w.property.2.1
          ⟨h₁.symm ▸ w.property.2.2.1,h⟩).elim
    exact Subtype.ext (Prod.ext h₁ h₂)
  have hSurj : Function.Surjective start := by
    intro v
    obtain ⟨a,b,ha,hb,haV,hVb,hAdj⟩ :=
      actual_origin_null_contact_has_consecutive_pair Γ P Q p f hp hP hQ r hr v.val hNe
    have he : a = v.val := by
      apply haV.antisymm
      exact le_of_not_gt fun h => hAdj v.val v.property.1 ⟨h,hVb⟩
    subst a
    exact ⟨⟨(v.val,b),v.property.1,hb,hVb,hAdj,v.property.2⟩,rfl⟩
  exact ⟨Equiv.ofBijective start ⟨hInj,hSurj⟩,fun _ => rfl⟩

/-- The exact count of retained cusp quotient base sides equals its
physical contact count, with multiplicity read from the same original period. -/
theorem actual_origin_null_fan_period_valence (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hr : 0 < r)
    (hNe : (actualOriginNullContactAbscissas Γ P Q r).Nonempty) :
    let E := actualOriginNullContactAbscissas Γ P Q r
    let F : Set (ℝ × ℝ) := {v | v.1 ∈ E ∧ v.2 ∈ E ∧ v.1 < v.2 ∧
      (∀ c ∈ E, ¬ (v.1 < c ∧ c < v.2)) ∧ v.1 ∈ Ico (0 : ℝ) 1}
    Nat.card F = Nat.card ↥(E ∩ Ico (0 : ℝ) 1) := by
  intro E F
  obtain ⟨e,_⟩ := actual_origin_null_fan_period_sides_equiv_contacts Γ P Q p f hp hP hQ r hr hNe
  exact Nat.card_congr e

end WP.V5.Brownian.BC
