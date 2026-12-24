import Papers.WP.Proof.External.Classical.ActualTeissierFromOneRow

/-! It suffices to slice the one-parameter family (m x + y, y) for
arbitrarily large m. The middle cycle must have positive rank. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K]

def PositiveMiddleSlice (K : Type) [Field K] (μ : ℕ → ℝ) (k : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (q : T ⟶ Spec (CommRingCat.of K)) (_ : IsProper q)
    (X Y Z : SurfacePointCut q) (s : ℝ),
    0 < s ∧ 0 < Y.rank ∧
    (actualProperCycleDegree q X.cycle : ℝ) = s * μ (k - 1) ∧
    (actualProperCycleDegree q Y.cycle : ℝ) = s * μ k ∧
    (actualProperCycleDegree q Z.cycle : ℝ) = s * μ (k + 1) ∧
    (0 < X.rank → CartierSlice X Y Z)

theorem PositiveMiddleSlice.step {μ : ℕ → ℝ} {k : ℕ} (h : PositiveMiddleSlice K μ k) :
    0 ≤ μ (k - 1) ∧ 0 < μ k ∧ μ (k - 1) * μ (k + 1) ≤ μ k ^ 2 := by
  obtain ⟨T, q, hq, X, Y, Z, s, hs, hy, h₁, h₂, h₃, hX⟩ := h
  have H : ScaledCartierSlice K μ k := ⟨T, q, hq, X, Y, Z, s, hs.ne', h₁, h₂, h₃, hX⟩
  rw [X.degree_eq, Int.cast_natCast] at h₁
  rw [Y.degree_eq, Int.cast_natCast] at h₂
  refine ⟨?_, ?_, H.cycleCut.teissier⟩
  · apply nonneg_of_mul_nonneg_right _ hs
    rw [← h₁]
    positivity
  · apply pos_of_mul_pos_right _ hs.le
    rw [← h₂]
    positivity

variable {A : Type} [CommRing A] [Algebra ℝ A]

def CofinalCartierRows (K : Type) [Field K] (I : A →ₗ[ℝ] ℝ) (x y : A) (d : ℕ) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ ∀ k, 1 ≤ k → k < d →
    PositiveMiddleSlice K (fun i => I (((m : ℝ) • x + y) ^ (d - i) * y ^ i)) k

private theorem inside_row (x y : A) (i j m : ℕ) (hm : i + 1 ≤ m) :
    twoClassCone ((m : ℝ) • x + y) y (((i : ℝ) + 1) • x + ((j : ℝ) + 1) • y) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h : ((i : ℝ) + 1) / m ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hm)
  refine ⟨((i : ℝ) + 1) / m, j + 1 - ((i : ℝ) + 1) / m, by positivity,
    sub_nonneg.mpr (h.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))), ?_⟩
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hp.ne', add_assoc, ← add_smul, add_sub_cancel]

theorem CofinalCartierRows.teissier {I : A →ₗ[ℝ] ℝ} {x y : A} {d : ℕ}
    (h : CofinalCartierRows K I x y d) (a b : A)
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
  obtain ⟨m, hm, hs⟩ := h (i + u + 1)
  exact teissier_of_degreeRow I ((m : ℝ) • x + y) y
    (mixedMinors_of_adjacent (fun l hl hld => (hs l hl hld).step))
    (inside_row x y i j m (by omega)) (inside_row x y u v m (by omega)) k hk hd

end WP.NefFoundations
