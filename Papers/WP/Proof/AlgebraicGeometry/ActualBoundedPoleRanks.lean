import Papers.WP.Proof.AlgebraicGeometry.ActualPositivePoleCech

/-! Leading coefficients of pole orders away from jumps of the obstruction rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

theorem gap_pair (a : ℕ → ℕ) (ha : ∀ i, a i ≤ a (i + 1))
    {g n : ℕ} (hb : ∀ i, a i ≤ g) (hn : 2 * g ≤ n) :
    ∃ i j, i + j = n ∧ a (i + 1) ≤ a i ∧ a (j + 1) ≤ a j := by
  by_contra h
  have bound (k : ℕ) (hk : k ≤ n + 1) :
      k + a (n + 1 - k) ≤ a k + a (n + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₀ := ih (by omega)
      have h₁ := ha k
      have h₂ := ha (n - k)
      rw [show n + 1 - k = n - k + 1 by omega] at h₀
      rw [show n + 1 - (k + 1) = n - k by omega]
      by_cases hi : a (k + 1) ≤ a k
      · have hj : a (n - k + 1) > a (n - k) := by
          by_contra! hj
          exact h ⟨k, n-k, by omega, hi, hj⟩
        omega
      · omega
  have := bound (n + 1) le_rfl
  have := hb (n + 1)
  omega

variable {K A B D M : Type} [Field K] [CommRing A] [CommRing B] [CommRing D]
    [Algebra K A] [Algebra K D] [AddCommGroup M] [Module K M]
    (r : A →ₐ[K] D) (s : B →+* D) (t : A)

def Full (n : ℕ) : Prop :=
  ∀ a : A, ∃ (b : A) (f : B), (r t) ^ n * s f = r (a + t * b)

theorem Full.add {i j : ℕ} (hi : Full r s t i) (hj : Full r s t j) :
    Full r s t (i + j) := by
  intro a
  obtain ⟨b, f, hf⟩ := hi a
  obtain ⟨c, g, hg⟩ := hj 1
  refine ⟨b + c * (a + t * b), f * g, ?_⟩
  rw [pow_add, map_mul, mul_mul_mul_comm, hf, hg, ← map_mul]
  congr 1
  ring

variable (v : Dˣ) (hv : (v : D) = r t) (l : D →ₗ[K] M)

def principal (n : ℕ) : A →ₗ[K] M :=
  l.comp ((LinearMap.mulLeft K ((↑v⁻¹ : D) ^ n)).comp r.toLinearMap)

include hv in
theorem principal_mono (n : ℕ) :
    LinearMap.range (principal r v l n) ≤ LinearMap.range (principal r v l (n+1)) := by
  rintro _ ⟨a, rfl⟩
  refine ⟨t * a, ?_⟩
  change l ((↑v⁻¹ : D) ^ (n + 1) * r (t * a)) = l ((↑v⁻¹ : D) ^ n * r a)
  rw [map_mul r, ← hv, pow_succ, mul_assoc, ← mul_assoc (↑v⁻¹ : D), Units.inv_mul, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
