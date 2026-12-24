import Papers.WP.Proof.Local.BallBorel.ClassicalRoots
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Papers.WP.Proof.Geometry.ParabolicThinCoverage

/-! Pointwise displacement monotonicity is proved by descending the existing
actual SL hyperbolic/parabolic coordinate formulas to PSL. No free SL lift of
the entire group, raw preimage freeness, or selected length field is used. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation

/-- Actual pointwise displacement cannot decrease under a nonzero positive
power of an element of a discrete torsion-free PSL group. -/
theorem point_displacement_le_positive_power (Gamma : Subgroup PSL2)
    [DiscreteTopology Gamma] (hTF : TorsionFree Gamma) (b : PSL2) (hb : b ∈ Gamma)
    (m : ℕ) (hm : 0 < m) (z : ℍ) :
    dist z (act b z) ≤ dist z (act (b ^ m) z) := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective b
  have ht := ClassicalRoots.abs_trace_ge_two Gamma hTF A hb
  change dist z ((QuotientGroup.mk A : PSL2) • z) ≤
    dist z (((QuotientGroup.mk A : PSL2) ^ m) • z)
  rw [← QuotientGroup.mk_pow, mk_smul, mk_smul]
  rcases lt_or_eq_of_le ht with ht | ht
  · exact WP.Geometry.HyperbolicCompactCore.hyperbolic_displacement_le_pow A ht m hm z
  · obtain ⟨P, q, hform⟩ :=
      WP.Geometry.HyperbolicMargulis.exists_signed_unipotent_frame A ht.symm
    exact WP.Geometry.HyperbolicCusps.parabolic_displacement_le_pow P A q hform m hm z

/-- Ordinary primitive-power decomposition with its displacement comparison
at EVERY actual basepoint. The latter is a proved coordinate-formula bridge. -/
theorem exists_primitive_power_with_displacement (Gamma : Subgroup PSL2)
    [DiscreteTopology Gamma] (hTF : TorsionFree Gamma)
    (a : PSL2) (ha : a ∈ Gamma) (hne : a ≠ 1) :
    ∃ b : PSL2, IsPrimitiveIn Gamma b ∧ ∃ m : ℕ, 0 < m ∧ b ^ m = a ∧
      ∀ z : ℍ, dist z (act b z) ≤ dist z (act a z) := by
  obtain ⟨b, hb, m, hm, hpow⟩ :=
    ClassicalRoots.exists_primitive_positive_power Gamma hTF a ha hne
  refine ⟨b, hb, m, hm, hpow, ?_⟩
  intro z
  rw [← hpow]
  exact point_displacement_le_positive_power Gamma hTF b hb.1 m hm z

theorem exists_primitive_zpower_with_displacement (Gamma : Subgroup PSL2)
    [DiscreteTopology Gamma] (hTF : TorsionFree Gamma)
    (a : PSL2) (ha : a ∈ Gamma) (hne : a ≠ 1) :
    ∃ b : PSL2, IsPrimitiveIn Gamma b ∧ ∃ k : ℤ, k ≠ 0 ∧ b ^ k = a ∧
      ∀ z : ℍ, dist z (act b z) ≤ dist z (act a z) := by
  obtain ⟨b, hb, m, hm, hpow, hd⟩ :=
    exists_primitive_power_with_displacement Gamma hTF a ha hne
  refine ⟨b, hb, (m : ℤ), by exact_mod_cast hm.ne', ?_, hd⟩
  simpa only [zpow_natCast] using hpow

end WP.V5.Local.BallBorel
