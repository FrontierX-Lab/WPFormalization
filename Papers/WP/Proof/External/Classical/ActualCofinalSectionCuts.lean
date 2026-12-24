import Papers.WP.Proof.External.Classical.ActualMixedMinorsWithZeroTail
import Papers.WP.Proof.External.Classical.ActualTwistPolynomialNoGaps

/-! The one-parameter Cartier test needs no separate orientation,
nonvanishing or positivity conditions on degrees. Only the first
cohomology of the original structure module enters the section bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.NefFoundations

variable {K : Type} [Field K]
variable {A : Type} [CommRing A] [Algebra ℝ A]

def CofinalSectionCuts (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
    ScaledSectionCartierSlice K (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k

theorem CofinalSectionCuts.rows {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : CofinalSectionCuts K I x y d) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ MixedMinors d (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (twistPolynomial_no_gaps I x y d)
  obtain ⟨m, hm, hs⟩ := h (max N n)
  exact ⟨m, (le_max_left _ _).trans hm,
    mixedMinors_of_sectionCuts hs (hn m ((le_max_right _ _).trans hm))⟩

private theorem inside (x y : A) {a b : ℝ} (ha : 0 < a) (hb : 1 ≤ b)
    (m : ℕ) (hm : a ≤ m) : twoClassCone ((m : ℝ) • x + y) y (a • x + b • y) := by
  have hp := ha.trans_le hm
  have h : a / m ≤ 1 := (div_le_one hp).mpr hm
  refine ⟨a / m, b - a / m, by positivity, sub_nonneg.mpr (h.trans hb), ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hp.ne', add_assoc, ← add_smul, add_sub_cancel]

theorem CofinalSectionCuts.teissier {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : CofinalSectionCuts K I x y d) (a b : A)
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
