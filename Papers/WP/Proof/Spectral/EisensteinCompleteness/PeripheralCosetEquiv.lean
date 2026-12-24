import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspCosetPeriods
import Mathlib.GroupTheory.Coset.Basic

/-! Inversion identifies the two quotient indexings used by the same
actual peripheral unfolding. -/

noncomputable section
set_option autoImplicit false

open Set Function
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.EisensteinResidualClassical

open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable (Γ : Subgroup SL(2, ℝ)) (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

private theorem inverse_coset_eq_iff (g h : Γ) :
    leftPeripheralCoset Γ C j g⁻¹ = leftPeripheralCoset Γ C j h⁻¹ ↔
      (QuotientGroup.mk g : Γ ⧸ Subgroup.zpowers (C.generator j)) = QuotientGroup.mk h := by
  rw [leftPeripheralCoset_eq_iff, QuotientGroup.eq]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc
      (C.generator j) ^ m = ((C.generator j) ^ m * h⁻¹) * h := by group
      _ = g⁻¹ * h := by rw [hm]
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    calc
      g⁻¹ = (g⁻¹ * h) * h⁻¹ := by group
      _ = (C.generator j) ^ m * h⁻¹ := congrArg (fun x : Γ => x * h⁻¹) hm.symm

def originalPeripheralCosetEquiv : (Γ ⧸ Subgroup.zpowers (C.generator j)) ≃ CuspCosets Γ C j :=
  Equiv.ofBijective (fun q => leftPeripheralCoset Γ C j q.out⁻¹) (by
    constructor
    · intro q r h
      simpa only [QuotientGroup.out_eq'] using (inverse_coset_eq_iff Γ C j q.out r.out).mp h
    · intro d
      let q : Γ ⧸ Subgroup.zpowers (C.generator j) := QuotientGroup.mk d.out⁻¹
      refine ⟨q, ?_⟩
      have h : (QuotientGroup.mk q.out : Γ ⧸ Subgroup.zpowers (C.generator j)) = QuotientGroup.mk d.out⁻¹ :=
        QuotientGroup.out_eq' q
      have he := (inverse_coset_eq_iff Γ C j q.out d.out⁻¹).mpr h
      rw [inv_inv] at he
      exact he.trans (Quotient.out_eq d))

theorem originalPeripheralCosetEquiv_apply (q : Γ ⧸ Subgroup.zpowers (C.generator j)) :
    originalPeripheralCosetEquiv Γ C j q = leftPeripheralCoset Γ C j q.out⁻¹ := rfl

end WP.V5.Stage1.EisensteinResidualClassical
