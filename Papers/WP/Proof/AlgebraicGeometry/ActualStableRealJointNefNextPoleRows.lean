import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNefNextPoleBound

/-! Propagation of one-point weighted minors from lower-complexity differences. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop

def weightRise (b : ℝ) (i : ℕ) := b - 4 * ((i : ℝ) + 1)

theorem weightRise_eq (b : ℝ) (i : ℕ) :
    ratioWeight b (i + 1) = ratioWeight b i + weightRise b i := by
  simp only [ratioWeight, weightRise, Nat.cast_add, Nat.cast_one]
  ring

def rowScore (b : ℝ) (W : ℕ → ℝ) (i : ℕ) := ratioWeight b i * W (i + 1) / W i

/-- Conditions on a finite prefix before multiplication by a geometric factor.
The extra bounds only apply up to the maximum of the quadratic weight. -/
structure PoleBounds (b : ℝ) (n : ℕ) (W : ℕ → ℝ) : Prop where
  pos : ∀ i ≤ n + 2, 0 < W i
  lc : ∀ i ≤ n, W (i + 2) * W i ≤ W (i + 1) ^ 2
  scaled : ∀ i ≤ n, 0 < weightRise b i → rowScore b W (i + 1) ≤ rowScore b W i
  floor : ∀ i ≤ n, 0 < weightRise b i →
    ratioWeight b i + weightRise b i ^ 2 / 4 ≤ rowScore b W i

theorem pole_ratios {b z : ℝ} {n : ℕ} {U V : ℕ → ℝ}
    (hu : PoleBounds b n U) (hz : 0 < z)
    (h₀ : V 0 = U 0) (hr : ∀ i ≤ n + 1, V (i + 1) = U (i + 1) + z * V i) :
    (∀ i ≤ n + 2, 0 < V i) ∧
    (∀ i ≤ n + 1, U (i + 1) * V i ≤ V (i + 1) * U i) ∧
    (∀ i ≤ n, V (i + 2) * V i ≤ V (i + 1) ^ 2) := by
  have hp (i) (hi : i ≤ n + 2) : 0 < V i := by
    induction i with
    | zero => rw [h₀]; exact hu.pos _ hi
    | succ i ih => rw [hr i (by omega)]; exact add_pos (hu.pos _ hi) (mul_pos hz (ih (by omega)))
  have hx (i) (hi : i ≤ n) (h : U (i + 1) * V i ≤ V (i + 1) * U i) :
      U (i + 2) * V i ≤ V (i + 1) * U (i + 1) := by
    apply (mul_le_mul_iff_left₀ (hu.pos i (by omega))).mp
    have h₀ := hp i (by omega)
    have h₁ := hu.pos (i + 1) (by omega)
    linear_combination V i * hu.lc i hi + U (i + 1) * h
  have ho (i) (hi : i ≤ n + 1) : U (i + 1) * V i ≤ V (i + 1) * U i := by
    induction i with
    | zero =>
      rw [hr 0 (by omega), h₀, add_mul]
      exact le_add_of_nonneg_right (mul_nonneg (mul_pos hz
        (hu.pos _ (by omega))).le (hu.pos _ (by omega)).le)
    | succ i ih =>
      have h := hx i (by omega) (ih (by omega))
      rw [hr (i + 1) hi, hr i (by omega)]
      rw [hr i (by omega)] at h
      linear_combination z * h
  refine ⟨hp, ho, ?_⟩
  intro i hi
  have h := hx i hi (ho i (by omega))
  linear_combination h + V i * hr (i + 1) (by omega) - V (i + 1) * hr i (by omega)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.OnePointTop
