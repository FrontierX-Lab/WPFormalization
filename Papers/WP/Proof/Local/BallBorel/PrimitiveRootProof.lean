import Papers.WP.Proof.Local.T0.ClassicalFuchsian
import Papers.WP.Proof.Local.T0.PSLFreeActionOrdinaryTorsion

/-! Pure algebraic primitive-root extraction from the already registered
ordinary cyclic-centralizer theorem. No own paper conclusion is assumed. -/
noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PrimitiveRootProof
open WP.V5.RootedHolonomy

theorem exists_primitive_positive_power (Gamma : Subgroup G) [DiscreteTopology Gamma]
    (hTF : ∀ (a : Gamma) (m : ℕ), 0 < m → a ^ m = 1 → a = 1)
    (a : G) (ha : a ∈ Gamma) (hne : a ≠ 1) :
    ∃ b : G, PrimitiveIn Gamma b ∧ ∃ m : ℕ, 0 < m ∧ b ^ m = a := by
  let : IsCancelSMul Gamma ℍ := by
    apply isCancelSMul_of_discrete_no_finite_order Gamma
    intro g hg
    obtain ⟨m, hm, hp⟩ := hg.exists_pow_eq_one
    exact hTF g m hm hp
  obtain ⟨c, hc, hInf, hCent⟩ := WP.V5.ClassicalFuchsian.exists_cyclic_centralizer Gamma a ha hne
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((hCent a ha).1 (Commute.refl a))
  have hcne : c ≠ 1 := fun he => hInf (he.symm ▸ IsOfFinOrder.one)
  have hinj := injective_zpow_iff_not_isOfFinOrder.mpr hInf
  have hpc : PrimitiveIn Gamma c := by
    refine ⟨hc, hcne, ?_⟩
    intro d hd m hm hdm
    have hdc : Commute d c := by
      rw [← hdm]
      exact Commute.self_pow _ _
    have had : Commute a d := by
      rw [← hk]
      exact (hdc.zpow_right k).symm
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.mp ((hCent d hd).1 had)
    have hp : c ^ (l * (m : ℤ)) = c ^ (1 : ℤ) := by
      rw [zpow_mul, zpow_natCast, hl, hdm, zpow_one]
    have he : l * (m : ℤ) = 1 := hinj hp
    have hdiv : m ∣ 1 := ⟨l.natAbs, by
      simpa [Int.natAbs_mul, mul_comm] using (congrArg Int.natAbs he).symm⟩
    have hm1 := Nat.dvd_one.mp hdiv
    omega
  have hpci : PrimitiveIn Gamma c⁻¹ := by
    refine ⟨Gamma.inv_mem hc, inv_ne_one.mpr hcne, ?_⟩
    intro d hd m hm he
    apply hpc.2.2 d⁻¹ (Gamma.inv_mem hd) m hm
    simpa [inv_pow] using congrArg Inv.inv he
  have hkne : k ≠ 0 := by
    intro he
    apply hne
    rw [he, zpow_zero] at hk
    exact hk.symm
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have hn : 0 < n := by omega
    exact ⟨c, hpc, n, hn, by simpa using hk⟩
  · have hn : 0 < n := by omega
    exact ⟨c⁻¹, hpci, n, hn, by simpa [zpow_neg, inv_pow] using hk⟩

end WP.V5.Local.PrimitiveRootProof
