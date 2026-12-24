import Papers.WP.Proof.Geometry.ActualCuspArcWordOrbit

/-! Reversal of the two ordered cuffs descends to actual based cusp classes. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Function

variable {G : Type*} [Group G]

def reverseCuspWord (p a : G) := p * a⁻¹

def reverseCuspClass (p : G) : CuspOrbit p → CuspOrbit p :=
  Quotient.lift (fun a => cuspOrbit p (reverseCuspWord p a)) (by
    intro a b h
    have he : cuspOrbit p a = cuspOrbit p b := Quotient.sound h
    obtain ⟨n, rfl⟩ := (cuspOrbit_eq_iff p a b).mp he
    exact (cuspOrbit_eq_iff p _ _).mpr ⟨n, by
      rw [reverseCuspWord, reverseCuspWord, cuspConjugate_mul, cuspConjugate_period,
        cuspConjugate_inv]⟩)

theorem reverseCuspClass_involutive (p : G) : Involutive (reverseCuspClass p) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ a =>
    change cuspOrbit p (reverseCuspWord p (reverseCuspWord p a)) = cuspOrbit p a
    exact ((cuspOrbit_eq_iff p _ _).mpr ⟨1, by simp [cuspConjugate, reverseCuspWord,
      mul_assoc]⟩).symm

end WP.Geometry.HyperbolicGaps
