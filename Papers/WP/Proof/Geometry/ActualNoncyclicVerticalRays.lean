import Papers.WP.Proof.Geometry.ActualRecurrentVerticalRays
import Papers.WP.Proof.Geometry.ParabolicSelfNormalizer
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! Discrete noncyclic surface groups acting freely satisfy the heading
condition of the vertical-ray density argument. No generic choice of
endpoints is required. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open HyperbolicModel.Axial.AxisClassification HyperbolicModel.Axial.PrimitiveRoots
open HyperbolicCusps HyperbolicCollar HyperbolicThin HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups

private theorem upper_difference (A B : SL(2, ℝ)) (ha : A 1 0 = 0) (hb : B 1 0 = 0)
    (h₀ : A 0 0 = B 0 0) (h₁ : A 1 1 = B 1 1) :
    ∃ t : ℝ, A * B⁻¹ = unipotent t := by
  have hdet := B.property
  rw [Matrix.det_fin_two, hb, mul_zero, sub_zero] at hdet
  refine ⟨B 0 0 * (-B 0 1) + A 0 1 * B 0 0, ?_⟩
  apply Subtype.ext
  change A.val * Matrix.adjugate B.val = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unipotent, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      ha, hb, h₀, h₁, hdet, mul_comm (B 1 1) (B 0 0)]

private theorem upper_commutator (A B : SL(2, ℝ)) (ha : A 1 0 = 0) (hb : B 1 0 = 0) :
    ∃ t : ℝ, A * B * (B * A)⁻¹ = unipotent t := by
  apply upper_difference
  · change (A.val * B.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  · change (B.val * A.val) 1 0 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  · change (A.val * B.val) 0 0 = (B.val * A.val) 0 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, mul_comm]
  · change (A.val * B.val) 1 1 = (B.val * A.val) 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, mul_comm]

private theorem parabolic_diagonals (A : SL(2, ℝ)) (ha : A 1 0 = 0)
    (ht : |Matrix.trace A.val| = 2) : A 0 0 = A 1 1 := by
  obtain ⟨t, ht' | ht'⟩ := signed_unipotent_of_upper_parabolic A ha ht <;>
    rw [ht'] <;> rfl

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem upper_commute (hu : ∀ A ∈ Γ, A 1 0 = 0) (a b : Γ) : Commute a b := by
  let A : SL(2, ℝ) := a
  let B : SL(2, ℝ) := b
  have ha := hu A a.property
  have hb := hu B b.property
  apply Subtype.ext
  change A * B = B * A
  by_cases he : ∃ C ∈ Γ, 2 < |Matrix.trace C.val|
  · obtain ⟨C, hc, ht⟩ := he
    obtain ⟨s, hs⟩ := upper_commutator A B ha hb
    have hi : unipotent s ∈ Γ := by
      rw [← hs]
      exact Γ.mul_mem (Γ.mul_mem a.property b.property)
        (Γ.inv_mem (Γ.mul_mem b.property a.property))
    have hz := unipotent_zero_of_upper_hyperbolic Γ C hc (hu C hc) ht s hi
    have h0 : unipotent 0 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [unipotent]
    rw [hz, h0] at hs
    exact mul_inv_eq_one.mp hs
  · have hdiag (C : SL(2, ℝ)) (hc : C ∈ Γ) : C 0 0 = C 1 1 :=
      parabolic_diagonals C (hu C hc) (le_antisymm
        (not_lt.mp fun hh => he ⟨C, hc, hh⟩) (abs_trace_ge_two_of_mem Γ C hc))
    apply Subtype.ext
    change A.val * B.val = B.val * A.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hdiag A a.property,
        hdiag B b.property, mul_comm, add_comm]

theorem isCyclic_of_common_infinity (hu : ∀ A ∈ Γ, A 1 0 = 0) : IsCyclic Γ := by
  rcases subsingleton_or_nontrivial Γ with h | h
  · exact isCyclic_of_subsingleton
  obtain ⟨a, ha⟩ := exists_ne (1 : Γ)
  have hcent : ∃ δ : Γ, ∀ b : Γ, Commute b a ↔ ∃ n : ℤ, b = δ ^ n := by
    rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem Γ a a.property) with hlt | heq
    · obtain ⟨δ, _, _, _, _, _, _, hδ⟩ := exists_primitive_root_with_centralizer Γ a hlt
      exact ⟨δ, hδ⟩
    · obtain ⟨δ, _, _, _, _, _, hδ⟩ := exists_actual_parabolic_root Γ a ha heq.symm
      exact ⟨δ, hδ⟩
  obtain ⟨δ, hδ⟩ := hcent
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨δ, eq_top_iff.mpr fun b _ => ?_⟩
  obtain ⟨n, hn⟩ := (hδ b).mp (upper_commute Γ hu b a)
  exact Subgroup.mem_zpowers_iff.mpr ⟨n, hn.symm⟩

theorem movesEachHeading_of_noncyclic (hn : ¬IsCyclic Γ) : movesEachHeading Γ := by
  intro F
  let Δ := conjugatedGroup Γ F
  let : DiscreteTopology Δ := conjugatedGroup_discrete Γ F
  let : IsCancelSMul Δ ℍ := conjugatedGroup_free Γ F
  let e : Γ ≃* Δ := toFrameEquiv Γ F
  by_contra h
  have hu (D : SL(2, ℝ)) (hD : D ∈ Δ) : D 1 0 = 0 := by
    obtain ⟨A, hA⟩ := e.surjective (⟨D, hD⟩ : Δ)
    have he : F⁻¹ * (A : SL(2, ℝ)) * F = D := congrArg Subtype.val hA
    by_contra hc
    exact h ⟨A, A.property, he.symm ▸ hc, he.symm ▸ trace_ne_zero_of_free Δ D hD⟩
  let : IsCyclic Δ := isCyclic_of_common_infinity Δ hu
  exact hn (isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective)

/-- Geometric form for all noncyclic, free, discrete surface groups. -/
theorem recurrent_vertical_injective_null_of_noncyclic (hn : ¬IsCyclic Γ) :
    MeasureTheory.volume {x | returnsToCompact Γ x ∧ verticalInjective Γ x} = 0 :=
  recurrent_vertical_injective_null Γ (movesEachHeading_of_noncyclic Γ hn)

end WP.Geometry.HyperbolicGaps
