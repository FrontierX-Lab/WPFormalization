import Papers.WP.Proof.External.Classical.ActualPartitionRealizationCriterion

/-! The one-mark pushforward on the trinion from a degree-one square-zero class.
The section correction has the same cohomology class for all three labels. -/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing

open WP.AlgebraicGeometry

/-- The identities for a single stable pair, on specified source and target rings. -/
def ForgetfulAt {g n : ℕ} (B : DMClasses.{u} g n) (C : DMClasses.{u} g (n + 1)) : Prop :=
    ∃ (f : B.Carrier →+* C.Carrier) (p : C.Carrier →+ B.Carrier)
      (E : Fin n → C.Carrier),
      (∀ a, C.integral a = B.integral (p a)) ∧
      (∀ x a, p (x * f a) = p x * a) ∧
      p 1 = 0 ∧ p (C.psi 0) = (2 * (g : ℝ) - 2 + n) • (1 : B.Carrier) ∧
      p (C.psi 0 ^ 2) = B.kappa₁ ∧
      C.kappa₁ = f B.kappa₁ + C.psi 0 ∧
      (∀ i, p (E i) = 1) ∧
      (∀ i : Fin n, C.psi i.succ = f (B.psi i) + E i) ∧
      (∀ i, E i * C.psi i.succ = 0) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∀ i, C.psi 0 * E i = 0)

/-- The ground algebra map and integration give both maps. The three sections
meet the same numerical point class on the compactified curve. -/
theorem trinion_forgetfulAt (C : DMClasses.{0} 0 4)
    (h : ∀ i, C.kappa₁ = C.psi i) (hI : C.integral C.kappa₁ = 1)
    (hsq : C.kappa₁ ^ 2 = 0) : ForgetfulAt actualTrinionPointClasses C := by
  have hzero : C.integral 1 = 0 := by
    simpa only [pow_zero, Finset.prod_const_one, one_mul] using
      C.dimension_vanish 0 (fun _ => 0) (by decide)
  have hmul : C.kappa₁ * C.kappa₁ = 0 := by rwa [← sq]
  refine ⟨algebraMap ℝ C.Carrier, C.integral.toAddMonoidHom, fun _ => C.kappa₁,
    ?_, ?_, hzero, ?_, ?_, ?_, fun _ => hI, ?_, ?_, ?_, ?_⟩
  · intro a
    exact ((actualTrinionPointClasses_integral (C.integral a)).trans
      (actualComplexPointCycle_degree _)).symm
  · intro x a
    change ℝ at a
    change C.integral (x * algebraMap ℝ C.Carrier a) = C.integral x * (a : ℝ)
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · change C.integral (C.psi 0) = (2 * ((0 : ℕ) : ℝ) - 2 + (3 : ℕ)) • (1 : ℝ)
    rw [← h, hI]
    norm_num
  · change C.integral (C.psi 0 ^ 2) = 0
    rw [← h, hsq, map_zero]
  · change C.kappa₁ = algebraMap ℝ C.Carrier 0 + C.psi 0
    rw [map_zero, zero_add, h]
  · intro i
    change C.psi i.succ = algebraMap ℝ C.Carrier 0 + C.kappa₁
    rw [map_zero, zero_add, h]
  · intro i
    rw [← h]
    exact hmul
  · exact fun _ _ _ => hmul
  · intro i
    rw [← h]
    exact hmul

end WP.External.TopPairing
