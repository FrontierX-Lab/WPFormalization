import Papers.WP.Proof.External.Classical.ActualForgetfulFromPairingTests
import Papers.WP.Proof.External.Classical.ActualCommonGeometryFromChartSwaps

/-! Prove the two forgetful laws and the mixed transformation from integration
against pullbacks alone. No global duality or dimension bound on the ring is needed. -/

noncomputable section
set_option autoImplicit false
universe u

namespace WP.External.TopPairing

variable {g n : ℕ} {B : DMClasses.{u} g n} {C : DMClasses.{u} g (n + 1)}

def IntegralTestsAt (B : DMClasses.{u} g n) (C : DMClasses.{u} g (n + 1)) : Prop :=
  ∃ (f : B.Carrier →+* C.Carrier) (E : Fin n → C.Carrier),
    (∀ a, C.integral (f a) = 0) ∧
    (∀ a, C.integral (C.psi 0 * f a) = (2 * (g : ℝ) - 2 + n) * B.integral a) ∧
    (∀ a, C.integral (C.psi 0 ^ 2 * f a) = B.integral (B.kappa₁ * a)) ∧
    (∀ i a, C.integral (E i * f a) = B.integral a) ∧
    C.kappa₁ = f B.kappa₁ + C.psi 0 ∧
    (∀ i : Fin n, C.psi i.succ = f (B.psi i) + E i) ∧
    (∀ i, E i * C.psi i.succ = 0) ∧
    (∀ i j, i ≠ j → E i * E j = 0) ∧
    (∀ i, C.psi 0 * E i = 0)

theorem IntegralTestsAt.of_push (h : ForgetfulAt B C) : IntegralTestsAt B C := by
  obtain ⟨f, p, E, hI, hp, hz, hd, hk, hl, he, hold, hself, hdis, hnew⟩ := h
  refine ⟨f, E, ?_, ?_, ?_, ?_, hl, hold, hself, hdis, hnew⟩
  · intro a
    have hfa : p (f a) = 0 := by
      simpa only [one_mul, hz, zero_mul] using hp 1 a
    rw [hI, hfa, map_zero]
  · intro a
    rw [hI, hp, hd, smul_mul_assoc, one_mul, map_smul, smul_eq_mul]
  · intro a
    rw [hI, hp, hk]
  · intro i a
    rw [hI, hp, he, one_mul]

theorem IntegralTestsAt.of_pairing (h : PairingTestsAt B C) : IntegralTestsAt B C :=
  .of_push (forgetfulAt_of_pairingTests B C h)

variable (D : ∀ g n, DMClasses.{u} g n)
    (H : ∀ g n, Stable g n → IntegralTestsAt (D g n) (D g (n + 1)))

include H in
theorem forgetfulSections_of_integralTests : ForgetfulSectionData D := by
  intro g n hs
  obtain ⟨f, E, hz, hd, _, he, _, hold, hself, hdis, hnew⟩ := H g n hs
  exact ⟨f, E, hold, hself, hdis, hnew, hz, he, hd⟩

include H in
theorem kappaProjection_of_integralTests : KappaProjection D := by
  apply kappaProjection_of_pullback
  intro g n hs
  obtain ⟨f, E, _, _, hk, _, hl, hold, _, _, hnew⟩ := H g n hs
  refine ⟨f, fun a => (hk a).symm, ?_, ?_⟩
  · rw [hl, add_sub_cancel_right]
  · intro i
    rw [hold, mul_add, sq, mul_assoc _ _ (E i), hnew, mul_zero, add_zero]

end WP.External.TopPairing
