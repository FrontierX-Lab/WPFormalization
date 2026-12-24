import Mathlib.Tactic.Group

/-! Based cusp words of the original deck group modulo integer peripheral conjugacy. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Function

variable {G : Type*} [Group G]

/-- Conjugation of a based deck word by an integer peripheral power. -/
def cuspConjugate (p : G) (n : ℤ) (a : G) := p ^ n * a * (p ^ n)⁻¹

def cuspOrbitSetoid (p : G) : Setoid G where
  r a b := ∃ n : ℤ, cuspConjugate p n a = b
  iseqv := by
    refine ⟨fun a => ⟨0, by simp [cuspConjugate]⟩, ?_, ?_⟩
    · rintro a _ ⟨n, rfl⟩
      exact ⟨-n, by unfold cuspConjugate; rw [zpow_neg]; group⟩
    · rintro a _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
      exact ⟨m + n, by unfold cuspConjugate; rw [zpow_add]; group⟩

abbrev CuspOrbit (p : G) := Quotient (cuspOrbitSetoid p)

def cuspOrbit (p a : G) : CuspOrbit p := Quotient.mk _ a

theorem cuspOrbit_eq_iff (p a b : G) :
    cuspOrbit p a = cuspOrbit p b ↔ ∃ n : ℤ, cuspConjugate p n a = b :=
  Quotient.eq

theorem cuspConjugate_mul (p : G) (n : ℤ) (a b : G) :
    cuspConjugate p n (a * b) = cuspConjugate p n a * cuspConjugate p n b := by
  unfold cuspConjugate
  group

theorem cuspConjugate_inv (p : G) (n : ℤ) (a : G) :
    cuspConjugate p n a⁻¹ = (cuspConjugate p n a)⁻¹ := by
  unfold cuspConjugate
  group

theorem cuspConjugate_period (p : G) (n : ℤ) : cuspConjugate p n p = p := by
  unfold cuspConjugate
  rw [← zpow_add_one, add_comm n, zpow_add, zpow_one, mul_assoc, mul_inv_cancel, mul_one]

theorem cuspConjugate_surjective (p : G) (n : ℤ) : Surjective (cuspConjugate p n) :=
  fun b => ⟨cuspConjugate p (-n) b, by unfold cuspConjugate; rw [zpow_neg]; group⟩

end WP.Geometry.HyperbolicGaps
