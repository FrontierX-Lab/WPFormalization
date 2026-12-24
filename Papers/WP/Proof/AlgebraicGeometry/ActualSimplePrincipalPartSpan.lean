import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Vandermonde

/-! Generation of overlap functions by simple poles at the good affine coordinates. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {K : Type} [Field K]

/-- Membership of a vector-valued polynomial at infinitely many coordinates
forces membership of each coefficient, even in an infinite-dimensional space. -/
theorem actualVandermonde_coefficients_mem {V : Type} [AddCommGroup V] [Module K V]
    (W : Submodule K V) {G : Set K} (hG : G.Infinite) {n : ℕ} (c : ℕ → V)
    (h : ∀ a ∈ G, (∑ j ∈ Finset.range n, a ^ j • c j) ∈ W)
    {i : ℕ} (hi : i < n) : c i ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  let e := Set.Infinite.natEmbedding G hG
  let a : Fin n → K := fun j => (e j.val).val
  have ha : Function.Injective a :=
    Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  let v : Fin n → K := fun j => φ (c j.val)
  have hzero : v = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero ha
    intro j
    have hz := (Submodule.mem_dualAnnihilator φ).mp hφ _ (h (a j) (e j.val).property)
    rw [← Fin.sum_univ_eq_sum_range] at hz
    simp only [map_sum, map_smul, smul_eq_mul] at hz
    exact hz
  exact congrFun hzero ⟨i, hi⟩

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [CommRing D]
  [Module K A] [Module K B] [Algebra K D]

private theorem simplePole_sum (t u x : D) (htu : t * u = 1) (a : K) (n : ℕ) :
    (t - algebraMap K D a) * (∑ j ∈ Finset.range n, a ^ j • (u ^ (j + 1) * x)) =
      x - a ^ n • (u ^ n * x) := by
  let w (j : ℕ) := a ^ j • (u ^ j * x)
  have step (j : ℕ) :
      (t - algebraMap K D a) * (a ^ j • (u ^ (j + 1) * x)) = w j - w (j + 1) := by
    have hj : t * (u ^ (j + 1) * x) = u ^ j * x := by
      rw [← mul_assoc, pow_succ' u j, ← mul_assoc, htu, one_mul]
    rw [sub_mul, mul_smul_comm, hj, ← Algebra.smul_def, smul_smul, ← pow_succ']
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun i _ => step i), Finset.sum_range_sub']
  simp only [w, pow_zero, one_mul, one_smul]

/-- On a two-chart overlap with reciprocal coordinates, the functions admitting
a pair of simple principal parts at good coordinates span the whole overlap.
The second chart has denominator 1 − a·u, and the first has denominator t − a. -/
theorem actualSimplePrincipalParts_span_top (r₀ : A →ₗ[K] D) (r₁ : B →ₗ[K] D)
    (t u : D) (htu : t * u = 1)
    (h₀ : ∀ z : D, ∃ (n : ℕ) (x : A), r₀ x = t ^ n * z)
    (h₁ : ∀ z : D, ∃ (n : ℕ) (y : B), r₁ y = u ^ n * z)
    {G : Set K} (hG : G.Infinite) :
    Submodule.span K {w : D | ∃ a ∈ G, ∃ x y,
      (t - algebraMap K D a) * w = r₀ x - t * r₁ y} = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨i, x, hx⟩ := h₀ (t * z)
  obtain ⟨j, y, hy⟩ := h₁ (u * z)
  rw [← mul_assoc, ← pow_succ] at hx hy
  let n := j + (i + 1)
  have hi : i < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_left _ _)
  have hCancel : u ^ (i + 1) * r₀ x = z := by
    rw [hx, ← mul_assoc, ← mul_pow, mul_comm u t, htu, one_pow, one_mul]
  have hTail : u ^ n * r₀ x = t * r₁ y := by
    rw [show n = j + (i + 1) from rfl, pow_add, mul_assoc, hCancel, hy, pow_succ' u j,
      ← mul_assoc t, ← mul_assoc t, htu, one_mul]
  let c (k : ℕ) := u ^ (k + 1) * r₀ x
  rw [← hCancel]
  apply actualVandermonde_coefficients_mem _ hG c _ hi
  intro a ha
  apply Submodule.subset_span
  refine ⟨a, ha, x, a ^ n • y, ?_⟩
  dsimp only [c]
  rw [simplePole_sum t u _ htu, hTail, map_smul, mul_smul_comm]

end WP.AlgebraicGeometry
