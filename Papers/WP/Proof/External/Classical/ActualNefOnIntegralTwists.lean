import Papers.WP.Proof.AlgebraicGeometry.ActualNefMixedDegreesOnClosure

/-!
# Extension of mixed inequalities from integral twists

The original class representatives only have to be specified for integral
ample twists. Their positive real multiples and all limits are handled by
homogeneity and continuity of each mixed integral.
-/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology

namespace WP.NefFoundations

/-- Independent rescaling of the two classes contributes the same square
factor on both sides, including at the endpoints k=1 and k=d-1. -/
theorem mixedDegree_rescale {A : Type*} [CommRing A] [Algebra ℝ A]
    (I : A →ₗ[ℝ] ℝ) (a b : A) (s t : ℝ) (d k : ℕ) (hk : 1 ≤ k) (hd : k < d)
    (h : I (a ^ (d - (k - 1)) * b ^ (k - 1)) * I (a ^ (d - (k + 1)) * b ^ (k + 1)) ≤
      I (a ^ (d - k) * b ^ k) ^ 2) :
    I ((s • a) ^ (d - (k - 1)) * (t • b) ^ (k - 1)) *
      I ((s • a) ^ (d - (k + 1)) * (t • b) ^ (k + 1)) ≤
      I ((s • a) ^ (d - k) * (t • b) ^ k) ^ 2 := by
  have he (j : ℕ) : I ((s • a) ^ (d - j) * (t • b) ^ j) =
      (s ^ (d - j) * t ^ j) * I (a ^ (d - j) * b ^ j) := by
    rw [smul_pow, smul_pow, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  have hc : s ^ (d - (k - 1)) * t ^ (k - 1) * (s ^ (d - (k + 1)) * t ^ (k + 1)) =
      (s ^ (d - k) * t ^ k) ^ 2 := by
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add, mul_pow, ← pow_mul, ← pow_mul]
    congr 2 <;> omega
  rw [he, he, he, mul_mul_mul_comm, hc,
    mul_pow (s ^ (d - k) * t ^ k) (I (a ^ (d - k) * b ^ k)) 2]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Positive multiples of the given representatives. -/
def positiveDivisorRays (S : Set V) : Set V :=
  {z | ∃ (s : ℝ) (x : V), 0 < s ∧ x ∈ S ∧ z = s • x}

/-- A single fixed correction H along all positive integral multiples
suffices to produce the required point of the closed cone. -/
theorem mem_closure_rays_of_twists {S : Set V} (x H : V)
    (h : ∀ m : ℕ, ((m : ℝ) + 1) • x + H ∈ S) :
    x ∈ closure (positiveDivisorRays S) := by
  let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun m => x + t m • H) atTop (𝓝 x) := by
    simpa only [zero_smul, add_zero] using
      (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := H)))
  apply isClosed_closure.mem_of_tendsto hl
  apply Eventually.of_forall
  intro m
  apply subset_closure
  refine ⟨t m, _, by unfold t; positivity, h m, ?_⟩
  have hn : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [smul_add, smul_smul, show t m * ((m : ℝ) + 1) = 1 by
    exact one_div_mul_cancel hn, one_smul]

/-- Extend the mixed inequality to the closure of the positive rays. -/
theorem mixedDegree_on_closed_rays [FiniteDimensional ℝ V]
    {A : Type*} [CommRing A] [Algebra ℝ A] (D : V →ₗ[ℝ] A)
    (I : A →ₗ[ℝ] ℝ) (S : Set V) (d k : ℕ) (hk : 1 ≤ k) (hd : k < d)
    (h : ∀ x ∈ S, ∀ y ∈ S,
      I (D x ^ (d - (k - 1)) * D y ^ (k - 1)) *
        I (D x ^ (d - (k + 1)) * D y ^ (k + 1)) ≤ I (D x ^ (d - k) * D y ^ k) ^ 2)
    {a b : A} (ha : a ∈ D '' closure (positiveDivisorRays S))
    (hb : b ∈ D '' closure (positiveDivisorRays S)) :
    I (a ^ (d - (k - 1)) * b ^ (k - 1)) * I (a ^ (d - (k + 1)) * b ^ (k + 1)) ≤
      I (a ^ (d - k) * b ^ k) ^ 2 := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  refine actualNefMixedDegrees_on_closure D I (positiveDivisorRays S) d k ?_ hx hy
  rintro _ ⟨s, u, _, hu, rfl⟩ _ ⟨t, v, _, hv, rfl⟩
  rw [map_smul, map_smul]
  exact mixedDegree_rescale I (D u) (D v) s t d k hk hd (h u hu v hv)

end WP.NefFoundations
