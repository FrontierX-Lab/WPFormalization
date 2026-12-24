import Papers.WP.Proof.External.Classical.ActualAdjointPushforward

/-! Four fibrewise tests on the given pullback suffice to determine the one-mark
pushforward on the unit, the new cotangent line, its square, and every section. -/

noncomputable section
set_option autoImplicit false
universe u

namespace WP.External.TopPairing

variable {g n : ℕ} (B : DMClasses.{u} g n) (C : DMClasses.{u} g (n + 1))

/-- Pullback and section conditions on the original rings with no pushforward supplied. -/
def PairingTestsAt : Prop :=
  ∃ (_ : FiniteDimensional ℝ B.Carrier) (_ : (productPairing B.integral).Nondegenerate)
    (f : B.Carrier →ₐ[ℝ] C.Carrier) (E : Fin n → C.Carrier),
    (∀ a, C.integral (f a) = 0) ∧
    (∀ a, C.integral (C.psi 0 * f a) = (2 * (g : ℝ) - 2 + n) * B.integral a) ∧
    (∀ a, C.integral (C.psi 0 ^ 2 * f a) = B.integral (B.kappa₁ * a)) ∧
    (∀ i a, C.integral (E i * f a) = B.integral a) ∧
    C.kappa₁ = f B.kappa₁ + C.psi 0 ∧
    (∀ i : Fin n, C.psi i.succ = f (B.psi i) + E i) ∧
    (∀ i, E i * C.psi i.succ = 0) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧
    (∀ i, C.psi 0 * E i = 0)

theorem forgetfulAt_of_pairingTests (t : PairingTestsAt B C) : ForgetfulAt B C := by
  obtain ⟨_, h, f, E, hz, hd, hk, he, hl, hold, hself, hdis, hnew⟩ := t
  refine ⟨f.toRingHom, (adjointPush B.integral C.integral h f).toAddMonoidHom, E,
    adjointPush_integral _ _ h f, adjointPush_projection _ _ h f, ?_, ?_,
    adjointPush_eq _ _ h f _ _ hk, hl, ?_, hold, hself, hdis, hnew⟩
  · refine adjointPush_eq _ _ h f _ _ fun a => ?_
    rw [one_mul, hz, zero_mul, map_zero]
  · refine adjointPush_eq _ _ h f _ _ fun a => ?_
    rw [hd, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  · intro i
    refine adjointPush_eq _ _ h f _ _ fun a => ?_
    rw [he, one_mul]

end WP.External.TopPairing
