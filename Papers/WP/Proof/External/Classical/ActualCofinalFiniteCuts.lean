import Papers.WP.Proof.External.Classical.ActualOnePointNefAtFiniteCuts
import Papers.WP.Proof.External.Classical.ActualCofinalSectionCuts

/-! A common nonzero scale within each triple suffices. No global sign is
chosen, and a terminal block of zero degrees is allowed. -/

noncomputable section
set_option autoImplicit false
namespace WP.NefFoundations

variable {K : Type} [Field K] {M : ℕ → ℝ} {d : ℕ}

theorem ScaledInterpolatingCartierSlice.neighbors {k : ℕ}
    (h : ScaledInterpolatingCartierSlice K M k) :
    0 ≤ M (k - 1) * M k ∧ 0 ≤ M k * M (k + 1) := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, h₁, h₂, h₃, _⟩ := h
  rw [X.degree_eq, Int.cast_natCast] at h₁
  rw [Y.degree_eq, Int.cast_natCast] at h₂
  rw [Z.degree_eq, Int.cast_natCast] at h₃
  constructor
  · apply nonneg_of_mul_nonneg_right _ (mul_self_pos.mpr hs)
    rw [mul_mul_mul_comm, ← h₁, ← h₂]
    positivity
  · apply nonneg_of_mul_nonneg_right _ (mul_self_pos.mpr hs)
    rw [mul_mul_mul_comm, ← h₂, ← h₃]
    positivity

private theorem same_sign (hs : ∀ k, k < d → 0 ≤ M k * M (k + 1))
    (hz : ∀ k, k < d → M k = 0 → M (k + 1) = 0)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ d) : 0 ≤ M i * M j := by
  induction j, hij using Nat.le_induction with
  | base => exact mul_self_nonneg _
  | succ j hij ih =>
    by_cases h : M j = 0
    · rw [hz j hj h, mul_zero]
    apply nonneg_of_mul_nonneg_left _ (mul_self_pos.mpr h)
    rw [show M i * M (j + 1) * (M j * M j) = M i * M j * (M j * M (j + 1)) by ring]
    exact mul_nonneg (ih (by omega)) (hs j hj)

theorem mixedMinors_of_finiteCuts
    (hc : ∀ k, 1 ≤ k → k < d → M k ≠ 0 → ScaledInterpolatingCartierSlice K M k)
    (hz : ∀ k, k < d → M k = 0 → M (k + 1) = 0) : MixedMinors d M := by
  intro i j hij hj
  by_cases hd : d ≤ 1
  · rw [show i = j by omega, mul_comm]
  have hs (k : ℕ) (hk : k < d) : 0 ≤ M k * M (k + 1) := by
    by_cases h₀ : M (k+1) = 0
    · rw [h₀, mul_zero]
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact (hc 1 le_rfl (by omega) h₀).neighbors.1
    exact (hc k hp hk (fun h => h₀ (hz k hk h))).neighbors.2
  induction j, hij using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ j hij ih =>
    by_cases h : M j = 0
    · have he := hz j (by omega) h
      rw [hz (j+1) hj he, he, mul_zero, mul_zero]
    by_cases ht : M (j+1) = 0
    · rw [hz (j+1) hj ht, ht, mul_zero, mul_zero]
    have h₁ := (hc (j+1) (by omega) hj ht).teissier
    simp only [Nat.add_sub_cancel] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ (same_sign hs hz i j hij (by omega))
    have h₃ := mul_le_mul_of_nonneg_right (ih (by omega)) (hs j (by omega))
    apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero h)
    linarith only [h₂, h₃]

variable {A : Type} [CommRing A] [Algebra ℝ A]

def CofinalFiniteCuts (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
    I (((m : ℝ) • x + y) ^ (d - k) * y ^ k) ≠ 0 →
    ScaledInterpolatingCartierSlice K (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k

theorem CofinalFiniteCuts.rows {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : CofinalFiniteCuts K I x y d) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ MixedMinors d (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (twistPolynomial_no_gaps I x y d)
  obtain ⟨m, hm, hs⟩ := h (max N n)
  exact ⟨m, (le_max_left _ _).trans hm,
    mixedMinors_of_finiteCuts hs (hn m ((le_max_right _ _).trans hm))⟩

private theorem inside (x y : A) {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (m : ℕ) (hm : a ≤ m) : twoClassCone ((m : ℝ) • x + y) y (a • x + b • y) := by
  have hp := ha.trans_le hm
  have h : a / m ≤ 1 := (div_le_one hp).mpr hm
  refine ⟨a / m, b - a / m, by positivity, sub_nonneg.mpr (h.trans hb), ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hp.ne', add_assoc, ← add_smul, add_sub_cancel]

theorem CofinalFiniteCuts.teissier {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : CofinalFiniteCuts K I x y d) (a b : A)
    (ha : twoClassCone x y a) (hb : twoClassCone x y b) (k : ℕ) (hk : 1 ≤ k) (hd : k < d) :
    I (a ^ (d - (k - 1)) * b ^ (k - 1)) * I (a ^ (d - (k + 1)) * b ^ (k + 1)) ≤
      I (a ^ (d - k) * b ^ k) ^ 2 := by
  let D : ℝ × ℝ →ₗ[ℝ] A :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight x + (LinearMap.snd ℝ ℝ ℝ).smulRight y
  have mem (z : A) (hz : twoClassCone x y z) :
      z ∈ D '' closure (positiveDivisorRays positiveIntegralPairs) := by
    obtain ⟨s, t, hs, ht, rfl⟩ := hz
    rw [closure_positiveIntegralPairs]
    exact ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  refine mixedDegree_on_closed_rays D I positiveIntegralPairs d k hk hd ?_ (mem a ha) (mem b hb)
  rintro _ ⟨i, j, rfl⟩ _ ⟨u, v, rfl⟩
  obtain ⟨m, hm, hs⟩ := h.rows (i + u + 1)
  have hi : ((i : ℝ) + 1) ≤ m := by exact_mod_cast (by omega : i + 1 ≤ m)
  have hu : ((u : ℝ) + 1) ≤ m := by exact_mod_cast (by omega : u + 1 ≤ m)
  exact teissier_of_degreeRow I ((m : ℝ) • x + y) y hs
    (inside x y (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg j)) m hi)
    (inside x y (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg v)) m hu) k hk hd

end WP.NefFoundations
