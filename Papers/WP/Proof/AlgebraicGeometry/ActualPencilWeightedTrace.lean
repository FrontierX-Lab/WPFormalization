import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPolynomialBounds

/-! Weighted polynomial bounds for pencil tables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

variable {K ι : Type} [Field K]

variable [Fintype ι] {B : Type} [CommRing B] [Algebra K[X] B]
    {w : ι → ℕ} {b : Basis ι K[X] B}

local notation "τ" => Algebra.traceForm K[X] B

/-- At the second end of the pencil the given leading algebra has
nondegenerate trace. The first condition uses the original chart basis. -/
structure Weighted (w : ι → ℕ) (b : Basis ι K[X] B) : Prop where
  product : ∀ i j k, Bound (w i + w j) (w k) (b.repr (b i * b j) k)
  regular : ∀ v : ι → K, (∀ j, ∑ i, v i * topCoeff (w i + w j) 0 (τ (b i) (b j)) = 0) →
    ∀ i, v i = 0

def Fits (w : ι → ℕ) (b : Basis ι K[X] B) (n : ℕ) (x : B) : Prop :=
  ∀ i, Bound n (w i) (b.repr x i)

def FitsDual (w : ι → ℕ) (b : Basis ι K[X] B) (n : ℕ) (f : Dual K[X] B) : Prop :=
  ∀ i, Bound (n + w i) 0 (f (b i))

theorem Fits.mul (h : Weighted w b) {n m : ℕ} {x y : B} (hx : Fits w b n x)
    (hy : Fits w b m y) : Fits w b (n + m) (x * y) := by
  intro k
  have e : b.repr (x * y) k =
      ∑ i, ∑ j, b.repr x i * (b.repr y j * b.repr (b i * b j) k) := by
    conv_lhs =>
      rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [e]
  refine Bound.sum fun i => Bound.sum fun j => ?_
  exact (hx i).mul ((hy j).mul (h.product i j k)
    (show m + (w i + w j) + w k ≤ w j + w k + (m + w i) by omega)) (by omega)

namespace Weighted

variable (h : Weighted w b)

include h in
theorem trace_bound (i j : ι) : Bound (w i + w j) 0 (τ (b i) (b j)) := by
  classical
  have he : τ (b i) (b j) = ∑ a, b.repr ((b i * b j) * b a) a := by
    rw [Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace b,
      Algebra.leftMulMatrix_apply, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    rfl
  rw [he]
  refine Bound.sum fun a => ?_
  have hx : Fits w b (w i + w j) (b i * b j) := h.product i j
  have ha : Fits w b (w a) (b a) := by
    intro k
    rw [b.repr_self, Finsupp.single_apply]
    split_ifs with he
    · subst k
      intro _
      simp
    exact Bound.zero _ _
  exact (hx.mul h ha a).weaken (by omega)

theorem trace_eval (x : B) (j : ι) :
    τ x (b j) = ∑ i, b.repr x i * τ (b i) (b j) := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

include h in
theorem trace_fits {n : ℕ} {x : B} (hx : Fits w b n x) : FitsDual w b n (τ x) := by
  intro j
  rw [trace_eval]
  exact Bound.sum fun i => (hx i).mul (h.trace_bound i j) (by omega)

omit [Fintype ι] in
theorem fits_exists [Finite ι] (w : ι → ℕ) (b : Basis ι K[X] B) (x : B) :
    ∃ m, Fits w b m x := by
  let _ := Fintype.ofFinite ι
  exact ⟨Finset.univ.sup fun i => (b.repr x i).natDegree + w i, fun i _ =>
    Finset.le_sup (f := fun i => (b.repr x i).natDegree + w i) (Finset.mem_univ i)⟩

include h in
theorem reflect {n : ℕ} (x : B) (hx : FitsDual w b n (τ x)) : Fits w b n x := by
  obtain ⟨m, hm⟩ := fits_exists w b x
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm' : m ≤ n
    · exact fun i => (hm i).weaken (by omega)
    have ht : ∀ i, topCoeff m (w i) (b.repr x i) = 0 := by
      apply h.regular
      intro j
      have hh := (hx j).top_zero (show n + w j < m + w j by omega)
      rw [trace_eval, Bound.top_sum] at hh
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hh
      exact ((hm i).top_mul (h.trace_bound i j) (by omega)).symm
    exact ih (m - 1) (by omega) (fun i => (hm i).lower (ht i))

end Weighted

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
