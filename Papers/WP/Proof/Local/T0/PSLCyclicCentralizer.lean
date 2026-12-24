import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.ParabolicSelfNormalizer

/-! Actual PSL centralizers and normalizers use positive real representatives
inside their common geometric frame. No global PSL-to-SL section is needed. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.RootedHolonomy.PositiveFrame

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicThin
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar

private def standardNonidentity (A : SL(2, ℝ)) : Prop :=
  (∃ L : ℝ, 0 < L ∧ A = diagonal L) ∨ (∃ s : ℝ, s ≠ 0 ∧ A = unipotent s)

private theorem abs_trace_ge_two_of_framed_free (Γ : Subgroup G) [IsCancelSMul Γ ℍ]
    (P A : SL(2, ℝ)) (hA : projectInFrame P A ∈ Γ) : 2 ≤ |Matrix.trace A.val| := by
  have h := abs_trace_ge_two_of_free Γ (P*A*P⁻¹) hA
  rwa [trace_conjugate] at h

private theorem standard_frame (Γ : Subgroup G) [IsCancelSMul Γ ℍ]
    (a : G) (ha : a ∈ Γ) (hne : a ≠ 1) :
    ∃ (P A : SL(2, ℝ)), A ∈ group Γ P ∧ projectInFrame P A = a ∧ standardNonidentity A := by
  obtain ⟨B, rfl⟩ := QuotientGroup.mk_surjective a
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_free Γ B ha) with h | h
  · obtain ⟨P, hform⟩ := normal_form B h
    let L := traceLength B
    have hpos : diagonal L ∈ upperPositive := by
      change diagonal L 1 0 = 0 ∧ 0 < diagonal L 0 0
      norm_num [diagonal_val, Real.exp_pos]
    have he : projectInFrame P (diagonal L) = project B := by
      change project (P*diagonal L*P⁻¹) = project B
      rcases hform with hB | hB
      · rw [hB]
      · rw [hB, project_neg]
    have hMem : projectInFrame P (diagonal L) ∈ Γ := by rwa [he]
    exact ⟨P, diagonal L, ⟨hpos, hMem⟩, he, Or.inl ⟨L, traceLength_pos B h, rfl⟩⟩
  · obtain ⟨P, s, hform⟩ := exists_signed_unipotent_frame B h.symm
    have hpos : unipotent s ∈ upperPositive := by
      change unipotent s 1 0 = 0 ∧ 0 < unipotent s 0 0
      norm_num [unipotent]
    have hc : projectInFrame P (inFrame P B) = project B := by
      change project (P*inFrame P B*P⁻¹) = project B
      congr 1
      unfold inFrame
      group
    have he : projectInFrame P (unipotent s) = project B := by
      rcases hform with hB | hB
      · rwa [hB] at hc
      · rwa [hB, projectInFrame_neg] at hc
    have hs : s ≠ 0 := by
      intro hzero
      apply hne
      rw [hzero, unipotent_zero, map_one] at he
      exact he.symm
    have hMem : projectInFrame P (unipotent s) ∈ Γ := by rwa [he]
    exact ⟨P, unipotent s, ⟨hpos, hMem⟩, he, Or.inr ⟨s, hs, rfl⟩⟩

private theorem diagonal_entries_distinct (L : ℝ) (hL : 0 < L) :
    diagonal L 0 0 ≠ diagonal L 1 1 := by
  intro h
  have he : Real.exp (L/2) = (Real.exp (L/2))⁻¹ := by simpa [diagonal_val] using h
  have hh := Real.exp_injective (he.trans (Real.exp_neg _).symm)
  linarith

private theorem lower_zero_of_commute_standard (A B : SL(2, ℝ))
    (hA : standardNonidentity A) (h : Commute A B) : B 1 0 = 0 := by
  rcases hA with ⟨L, hL, rfl⟩ | ⟨s, hs, rfl⟩
  · exact (offDiagonal_zero_of_commute_diagonal _ _ (by simp [diagonal_val])
      (by simp [diagonal_val]) (diagonal_entries_distinct L hL) h).2
  · obtain ⟨t, ht | ht⟩ := signed_unipotent_of_commute s hs B h
    · rw [ht]
      norm_num [unipotent]
    · rw [ht]
      change -(unipotent t 1 0) = 0
      norm_num [unipotent]

private theorem lower_zero_of_commute_standard_conjugate (A B : SL(2, ℝ))
    (hA : standardNonidentity A) (hB : Matrix.trace B.val ≠ 0)
    (h : Commute A (B*A*B⁻¹)) : B 1 0 = 0 := by
  rcases hA with ⟨L, hL, rfl⟩ | ⟨s, hs, rfl⟩
  · have h₁ : diagonal L 0 1 = 0 := by simp [diagonal_val]
    have h₂ : diagonal L 1 0 = 0 := by simp [diagonal_val]
    have hd := diagonal_entries_distinct L hL
    obtain ⟨h₃, h₄⟩ := offDiagonal_zero_of_commute_diagonal _ _ h₁ h₂ hd h
    exact (diagonal_of_conjugate_diagonal (diagonal L) B h₁ h₂ hd hB h₃ h₄).2
  · exact lower_entry_zero_of_commute_unipotent_conjugate B s hs h

private theorem exists_primitive_centralizer
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : Γ) (ha : a ≠ 1) :
    ∃ c : Γ, ¬IsOfFinOrder c ∧
      ∀ b : Γ, Commute b a ↔ ∃ k : ℤ, b = c^k := by
  have h : ∃ c : Γ, (∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η^k ≠ c) ∧
      ∀ b : Γ, Commute b a ↔ ∃ k : ℤ, b = c^k := by
    rcases lt_or_eq_of_le (WP.Geometry.HyperbolicModel.FreeLoops.abs_trace_ge_two Γ a) with hh | hh
    · obtain ⟨c, _, _, hp, _, _, _, hc⟩ := exists_primitive_root_with_centralizer Γ a hh
      exact ⟨c, hp, hc⟩
    · obtain ⟨c, _, _, _, _, hp, hc⟩ := exists_actual_parabolic_root Γ a ha hh.symm
      exact ⟨c, hp, hc⟩
  obtain ⟨c, hp, hc⟩ := h
  refine ⟨c, ?_, hc⟩
  intro hfinite
  obtain ⟨k, hk, hpow⟩ := hfinite.exists_pow_eq_one
  exact hp c (k+1) (by omega) (by rw [pow_succ, hpow, one_mul])

/-- The full cyclic centralizer in the original free, discrete PSL group. -/
theorem exists_cyclic_centralizer (Γ : Subgroup G) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : G) (ha : a ∈ Γ) (hne : a ≠ 1) :
    ∃ c : G, c ∈ Γ ∧ ¬IsOfFinOrder c ∧
      ∀ b ∈ Γ, Commute a b ↔ b ∈ Subgroup.zpowers c := by
  obtain ⟨P, A, hA, heA, hStd⟩ := standard_frame Γ a ha hne
  let Δ := group Γ P
  let : DiscreteTopology Δ := discrete Γ P
  let : IsCancelSMul Δ ℍ := free Γ P
  let A' : Δ := ⟨A, hA⟩
  let π := Γ.subtype.comp (projection Γ P)
  have hπ : Function.Injective π := Subtype.val_injective.comp (projection_injective Γ P)
  have hπA : π A' = a := heA
  have hA' : A' ≠ 1 := by
    intro h
    exact hne (hπA.symm.trans (h ▸ π.map_one))
  obtain ⟨C', hFin, hCent⟩ := exists_primitive_centralizer Δ A' hA'
  refine ⟨π C', (projection Γ P C').property, ?_, ?_⟩
  · intro h
    obtain ⟨k, hk, hpow⟩ := h.exists_pow_eq_one
    apply hFin
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,hπ ?_⟩
    simpa only [map_pow, map_one] using hpow
  · intro b hb
    rw [Subgroup.mem_zpowers_iff]
    constructor
    · intro hcomm
      obtain ⟨B, heB⟩ := projectInFrame_surjective P b
      have hTrace : Matrix.trace B.val ≠ 0 := by
        have hh := abs_trace_ge_two_of_framed_free Γ P B (heB ▸ hb)
        intro h
        rw [h, abs_zero] at hh
        exact (by norm_num : ¬(2 : ℝ) ≤ 0) hh
      have hAB : Commute A B := commute_of_framed_project_commute P A B hTrace
        (by rwa [heA, heB])
      obtain ⟨B₀, hB₀, heB₀⟩ := exists_positive_of_upper P B (lower_zero_of_commute_standard A B hStd hAB)
      have he : projectInFrame P B₀ = b := heB₀.trans heB
      have hMem : projectInFrame P B₀ ∈ Γ := by rwa [he]
      let B' : Δ := ⟨B₀, ⟨hB₀,hMem⟩⟩
      have hπB : π B' = b := he
      have hLifted : Commute B' A' := by
        change B'*A' = A'*B'
        apply hπ
        simpa only [map_mul, hπA, hπB] using hcomm.symm.eq
      obtain ⟨k, hk⟩ := (hCent B').mp hLifted
      refine ⟨k, ?_⟩
      simpa only [map_zpow, hπB] using (congrArg π hk).symm
    · rintro ⟨k,rfl⟩
      have hc := ((hCent (C'^k)).mpr ⟨k,rfl⟩).symm.map π
      rwa [hπA, map_zpow] at hc

/-- An element normalizing the commuting class in the original free discrete
PSL group already commutes with the reference element. -/
theorem commute_of_commute_conjugate (Γ : Subgroup G) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a b : G) (ha : a ∈ Γ) (hne : a ≠ 1) (hb : b ∈ Γ)
    (hcomm : Commute a (b*a*b⁻¹)) : Commute a b := by
  obtain ⟨P, A, hA, heA, hStd⟩ := standard_frame Γ a ha hne
  obtain ⟨B, heB⟩ := projectInFrame_surjective P b
  have hTrace (S : SL(2, ℝ)) (hS : projectInFrame P S ∈ Γ) : Matrix.trace S.val ≠ 0 := by
    have hh := abs_trace_ge_two_of_framed_free Γ P S hS
    intro h
    rw [h, abs_zero] at hh
    exact (by norm_num : ¬(2 : ℝ) ≤ 0) hh
  have heConj : projectInFrame P (B*A*B⁻¹) = b*a*b⁻¹ := by
    rw [map_mul, map_mul, map_inv, heA, heB]
  have hAB : Commute A (B*A*B⁻¹) := commute_of_framed_project_commute P A _
    (hTrace _ (heConj ▸ Γ.mul_mem (Γ.mul_mem hb ha) (Γ.inv_mem hb))) (by rwa [heA, heConj])
  obtain ⟨B₀, hB₀, heB₀⟩ := exists_positive_of_upper P B
    (lower_zero_of_commute_standard_conjugate A B hStd (hTrace B (heB ▸ hb)) hAB)
  have he : projectInFrame P B₀ = b := heB₀.trans heB
  let Δ := group Γ P
  let : DiscreteTopology Δ := discrete Γ P
  let : IsCancelSMul Δ ℍ := free Γ P
  let A' : Δ := ⟨A, hA⟩
  have hMem : projectInFrame P B₀ ∈ Γ := by rwa [he]
  let B' : Δ := ⟨B₀, ⟨hB₀,hMem⟩⟩
  let π := Γ.subtype.comp (projection Γ P)
  have hπ : Function.Injective π := Subtype.val_injective.comp (projection_injective Γ P)
  have hπA : π A' = a := heA
  have hπB : π B' = b := he
  have hA' : A' ≠ 1 := by
    intro h
    exact hne (hπA.symm.trans (h ▸ π.map_one))
  have hLifted : Commute A' (B'*A'*B'⁻¹) := by
    change A'*(B'*A'*B'⁻¹) = (B'*A'*B'⁻¹)*A'
    apply hπ
    simpa only [map_mul, map_inv, hπA, hπB] using hcomm.eq
  have hc : Commute B' A' := by
    rcases lt_or_eq_of_le (WP.Geometry.HyperbolicModel.FreeLoops.abs_trace_ge_two Δ A') with hp | hp
    · exact commute_of_commute_conjugate_hyperbolic Δ B' A' hp hLifted
    · exact commute_of_commute_conjugate_parabolic Δ B' A' hA' hp.symm hLifted
  simpa only [hπA, hπB] using hc.symm.map π

end WP.V5.RootedHolonomy.PositiveFrame
