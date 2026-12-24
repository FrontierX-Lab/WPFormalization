import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.ExteriorEvaluation

/-! Absorption of the scalar costs of a fixed Appendix S pattern. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.SublinearEnvelope

open Finset WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.ComplementaryAllocation

/-- Fixed-pattern scalar costs are at most `(M*t)^(M*t)`, where `t=m+r`.
The second radius is required to have bounded exterior complexity only when
it differs from the saddle radius. `L^r` permits the compact-radius cost of
the low extra-cusp sectors. -/
theorem allocation_saddle_prefactor_absorb (C K L : ℝ)
    (hC : 1 ≤ C) (hL : 1 ≤ L) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (D : ComplementaryAllocation) (r : ℕ) (x y : ℝ),
      (y ≠ x → D.outsideTopology.toNat ≤ r) →
      let m := D.carrierComplexity.toNat
      let b := D.blocks
      let w := D.stableVertices.card
      let t := m + r
      let E := 3 * (m + b) + w + 2 +
        (if y = x then 0 else 5 * (D.outsideTopology.toNat + (w - 1))) + b
      K * Real.sqrt (b : ℝ) * (C ^ E * Real.sqrt (w : ℝ)) *
        (C ^ (m + 1) * ((m - 1).factorial : ℝ)) * L ^ r ≤
          (((M * t : ℕ) : ℝ) ^ (M * t)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (max 64 (max C (max K L)))
  have hM64R : (64 : ℝ) ≤ M := (le_max_left _ _).trans hM.le
  have hM64 : 64 ≤ M := by exact_mod_cast hM64R
  have hCM : C ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans hM.le)
  have hKM : K ≤ M := (le_max_left _ _).trans
    ((le_max_right C _).trans ((le_max_right 64 _).trans hM.le))
  have hLM : L ≤ M := (le_max_right _ _).trans
    ((le_max_right C _).trans ((le_max_right 64 _).trans hM.le))
  refine ⟨M, by omega, ?_⟩
  intro D r x y hJ
  let m := D.carrierComplexity.toNat
  let b := D.blocks
  let w := D.stableVertices.card
  let t := m + r
  let E := 3 * (m + b) + w + 2 +
    (if y = x then 0 else 5 * (D.outsideTopology.toNat + (w - 1))) + b
  let B := ((M * t : ℕ) : ℝ)
  have hm : 1 ≤ m := by have h := D.carrier_stable; unfold m carrierComplexity; omega
  have hmt : m ≤ t := by dsimp [t]; omega
  have hrt : r ≤ t := Nat.le_add_left _ _
  have ht : 1 ≤ t := hm.trans hmt
  have hbSlot : b ≤ D.slots := by
    calc
      b = ∑ _i : Fin D.blocks, 1 := by simp [b]
      _ ≤ ∑ i, D.degree i := sum_le_sum fun i _ => D.degree_pos i
      _ ≤ D.slots := by have h := D.slot_budget; omega
  have hSlot : D.slots ≤ m + 2 := by
    have hs := D.carrier_stable
    unfold m carrierComplexity
    omega
  have hbt : b ≤ 3 * t := by omega
  have hwb : w ≤ b := by simpa [w, b] using D.stableVertices.card_le_univ
  have hE : E + (m + 1) + r + (m - 1) + 2 ≤ 64 * t := by
    dsimp only [E]
    by_cases h : y = x
    · simp only [h, ite_true]; omega
    · have hh := hJ h
      simp only [h, ite_false]; omega
  have hCMt : (M : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast (Nat.le_mul_of_pos_right M (by omega : 0 < t))
  have hB : 1 ≤ B := hC.trans (hCM.trans hCMt)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hKb : K ≤ B := hKM.trans hCMt
  have hCb : C ≤ B := hCM.trans hCMt
  have hLb : L ≤ B := hLM.trans hCMt
  have hBb : (b : ℝ) ≤ B := by
    dsimp [B]
    exact_mod_cast hbt.trans (Nat.mul_le_mul_right t (show 3 ≤ M by omega))
  have hSqrt : Real.sqrt (b : ℝ) * Real.sqrt (w : ℝ) ≤ B := by
    calc
      _ ≤ Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hwb)) (Real.sqrt_nonneg _)
      _ = (b : ℝ) := Real.mul_self_sqrt (by positivity)
      _ ≤ _ := hBb
  have hmB : ((m - 1 : ℕ) : ℝ) ≤ B := by
    have h₁ : t ≤ M * t := by simpa only [one_mul] using Nat.mul_le_mul_right t (show 1 ≤ M by omega)
    dsimp [B]
    exact_mod_cast (show m - 1 ≤ M * t by omega)
  have hfac : ((m - 1).factorial : ℝ) ≤ B ^ (m - 1) := by
    refine (show ((m - 1).factorial : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ (m - 1) by
      exact_mod_cast Nat.factorial_le_pow (m - 1)).trans ?_
    exact pow_le_pow_left₀ (by positivity) hmB _
  change K * Real.sqrt (b : ℝ) * (C ^ E * Real.sqrt (w : ℝ)) *
    (C ^ (m + 1) * ((m - 1).factorial : ℝ)) * L ^ r ≤ B ^ (M * t)
  calc
    _ = (K * (Real.sqrt (b : ℝ) * Real.sqrt (w : ℝ))) *
      (C ^ E * C ^ (m + 1) * L ^ r * ((m - 1).factorial : ℝ)) := by ring
    _ ≤ (B * B) * (B ^ E * B ^ (m + 1) * B ^ r * B ^ (m - 1)) := by
      have hsmall : K * (Real.sqrt (b : ℝ) * Real.sqrt (w : ℝ)) ≤ B * B :=
        mul_le_mul hKb hSqrt (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hB0
      have hQ : C ^ E * C ^ (m + 1) * L ^ r * ((m - 1).factorial : ℝ) ≤
          B ^ E * B ^ (m + 1) * B ^ r * B ^ (m - 1) :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul (pow_le_pow_left₀ (by linarith) hCb _)
              (pow_le_pow_left₀ (by linarith) hCb _) (by positivity) (by positivity))
            (pow_le_pow_left₀ (by linarith) hLb _) (by positivity) (by positivity))
          hfac (by positivity) (by positivity)
      exact mul_le_mul hsmall hQ (by positivity) (by positivity)
    _ = B ^ (E + (m + 1) + r + (m - 1) + 2) := by
      rw [show B * B = B ^ 2 by ring, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm 2]
    _ ≤ _ := pow_le_pow_right₀ hB (hE.trans (Nat.mul_le_mul_right t hM64))

end WP.V5.Stage1.SublinearEnvelope
