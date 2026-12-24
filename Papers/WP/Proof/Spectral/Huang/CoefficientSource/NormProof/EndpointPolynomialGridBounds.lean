import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.ReciprocalGenusGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
set_option autoImplicit false

open Set Polynomial
open scoped Polynomial

namespace WP.V5.Spectral

private theorem endpoint_derivative_of_interval_bound (P : ℝ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (M : ℝ) (hM : 0 ≤ M) (hP : ∀ x ∈ Icc (-1 : ℝ) 1, |P.eval x| ≤ M) :
    |P.derivative.eval 1| ≤ (d : ℝ) ^ 2 * M := by
  rcases eq_or_lt_of_le hM with hzero | hM'
  · have hPzero : P = 0 := by
      apply P.eq_zero_of_infinite_isRoot
      apply (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono
      intro x hx
      exact abs_eq_zero.mp (le_antisymm (hzero ▸ hP x hx) (abs_nonneg _))
    simp [hPzero, ← hzero]
  let R := M⁻¹ • P
  have hRdeg : R.degree ≤ d :=
    degree_le_of_natDegree_le ((natDegree_smul_le M⁻¹ P).trans hdeg)
  have hR (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : |R.eval x| ≤ 1 := by
    change |(M⁻¹ • P).eval x| ≤ 1
    rw [eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM')]
    exact (mul_le_mul_of_nonneg_left (hP x hx) (inv_nonneg.mpr hM)).trans_eq
      (inv_mul_cancel₀ hM'.ne')
  have hup := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := d) (P := R) (k := 1) (x := 1) le_rfl hRdeg hR
  have hneg := Polynomial.Chebyshev.eval_iterate_derivative_le_of_forall_abs_le_one
    (n := d) (P := -R) (k := 1) (x := 1) le_rfl
    (by simpa only [degree_neg] using hRdeg)
    (fun x hx => by simpa only [eval_neg, abs_neg] using hR x hx)
  simp only [Function.iterate_one, Polynomial.Chebyshev.derivative_T_eval_one, Int.cast_natCast] at hup hneg
  rw [derivative_neg, eval_neg] at hneg
  have habs : |R.derivative.eval 1| ≤ (d : ℝ) ^ 2 := abs_le.mpr ⟨by linarith, hup⟩
  change |(M⁻¹ • P).derivative.eval 1| ≤ (d : ℝ) ^ 2 at habs
  rw [derivative_smul, eval_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hM')] at habs
  have h := mul_le_mul_of_nonneg_left habs hM
  rw [← mul_assoc, mul_inv_cancel₀ hM'.ne', one_mul, mul_comm M] at h
  exact h

private theorem affine_half_interval (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : x ∈ Icc 0 a) :
    ∃ m : ℝ, a / 4 ≤ |m| ∧ ∀ y ∈ Icc (-1 : ℝ) 1, x + m * (y - 1) ∈ Icc 0 a := by
  by_cases hhalf : x ≤ a / 2
  · refine ⟨-(a - x) / 2, ?_, ?_⟩
    · rw [abs_of_nonpos (by linarith only [hx.2])]
      linarith only [hhalf]
    · intro y hy
      have ht : (1 - y) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
      have hnon : 0 ≤ (a - x) * ((1 - y) / 2) := mul_nonneg (sub_nonneg.mpr hx.2) ht.1
      have hle : (a - x) * ((1 - y) / 2) ≤ a - x :=
        mul_le_of_le_one_right (sub_nonneg.mpr hx.2) ht.2
      exact ⟨by nlinarith only [hx.1, hnon], by nlinarith only [hle]⟩
  · refine ⟨x / 2, ?_, ?_⟩
    · rw [abs_of_nonneg (div_nonneg hx.1 (by norm_num))]
      linarith only [lt_of_not_ge hhalf]
    · intro y hy
      have ht : (y + 1) / 2 ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith only [hy.1], by linarith only [hy.2]⟩
      have hnon : 0 ≤ x * ((y + 1) / 2) := mul_nonneg hx.1 ht.1
      have hle : x * ((y + 1) / 2) ≤ x := mul_le_of_le_one_right hx.1 ht.2
      exact ⟨by nlinarith only [hnon], by nlinarith only [hle, hx.2]⟩

/-- Apply the sharp endpoint comparison to the longer half-interval at each
point. The resulting derivative budget is uniform on the exact interval. -/
theorem polynomial_derivative_le_of_interval_bound (P : ℝ[X]) (d : ℕ) (hdeg : P.natDegree ≤ d)
    (a : ℝ) (ha : 0 < a) (M : ℝ) (hM : 0 ≤ M) (hP : ∀ x ∈ Icc 0 a, |P.eval x| ≤ M)
    {x : ℝ} (hx : x ∈ Icc 0 a) :
    |P.derivative.eval x| ≤ 4 / a * (d : ℝ) ^ 2 * M := by
  obtain ⟨m, hm, hMap⟩ := affine_half_interval a ha hx
  let A : ℝ[X] := C m * X + C (x - m)
  let R := P.comp A
  have hAdeg : A.natDegree ≤ 1 := by
    unfold A
    exact natDegree_add_le_of_degree_le (natDegree_mul_le.trans (by simp)) (by simp)
  have hRdeg : R.natDegree ≤ d := by
    exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hAdeg).trans (by simpa using hdeg))
  have hA (y : ℝ) : A.eval y = x + m * (y - 1) := by
    simp only [A, eval_add, eval_mul, eval_C, eval_X]
    ring
  have hR (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) : |R.eval y| ≤ M := by
    rw [show R.eval y = P.eval (A.eval y) by exact eval_comp]
    rw [hA]
    exact hP _ (hMap y hy)
  have hDer : R.derivative.eval 1 = m * P.derivative.eval x := by
    change (P.comp A).derivative.eval 1 = _
    rw [Polynomial.derivative_comp, eval_mul, eval_comp, hA]
    simp only [A, derivative_add, derivative_mul, derivative_C, derivative_X, zero_mul,
      add_zero, zero_add, mul_one, eval_C, sub_self, mul_zero, add_zero]
  have h := endpoint_derivative_of_interval_bound R d hRdeg M hM hR
  rw [hDer, abs_mul] at h
  have hscaled : (a / 4) * |P.derivative.eval x| ≤ (d : ℝ) ^ 2 * M :=
    (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans h
  calc
    |P.derivative.eval x| ≤ (d : ℝ)^2 * M / (a / 4) :=
      (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm (a / 4)] using hscaled)
    _ = 4 / a * (d : ℝ)^2 * M := by field_simp [ha.ne'] <;> ring

/-- Reciprocal-integer sampling on the physical interval, using the
longer-half derivative bound. -/
theorem reciprocalGenusGrid_polynomial_bound (P : ℝ[X]) (d G : ℕ) (hdeg : P.natDegree ≤ d)
    (hG : 0 < G) (hMesh : 8 * d ^ 2 ≤ G) (M : ℝ)
    (hZero : |P.eval 0| ≤ M) (hGrid : ∀ k : ℕ, G ≤ k → |P.eval (k : ℝ)⁻¹| ≤ M) :
    ∀ x ∈ Icc 0 (G : ℝ)⁻¹, |P.eval x| ≤ 2 * M := by
  let a := (G : ℝ)⁻¹
  let S := sSup ((fun x => |P.eval x|) '' Icc 0 a)
  have hGpos : 0 < (G : ℝ) := by exact_mod_cast hG
  have ha : 0 < a := inv_pos.mpr hGpos
  have hBdd : BddAbove ((fun x => |P.eval x|) '' Icc 0 a) :=
    (isCompact_Icc.image P.continuous.abs).bddAbove
  have hbound (x : ℝ) (hx : x ∈ Icc 0 a) : |P.eval x| ≤ S := le_csSup hBdd ⟨x, hx, rfl⟩
  have hS : 0 ≤ S := (abs_nonneg (P.eval 0)).trans (hbound 0 ⟨le_rfl, ha.le⟩)
  let C := 4 / a * (d : ℝ) ^ 2
  have hMeshR : (8 : ℝ) * (d : ℝ) ^ 2 ≤ (G : ℝ) := by exact_mod_cast hMesh
  have hC : C ≤ (G : ℝ) ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left hMeshR hGpos.le
    dsimp [C, a]
    rw [div_inv_eq_mul]
    nlinarith only [h]
  have hLip (x : ℝ) (hx : x ∈ Icc 0 a) (y : ℝ) (hy : y ∈ Icc 0 a) :
      |P.eval x - P.eval y| ≤ C * S * |x - y| := by
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := fun w => P.eval w)
      (C := C * S) (fun w _ => (P.hasDerivAt w).differentiableAt)
      (fun w hw => by
        rw [Real.norm_eq_abs, P.deriv]
        exact polynomial_derivative_le_of_interval_bound P d hdeg a ha S hS hbound hw)
      (convex_Icc 0 a) hy hx
    simpa only [Real.norm_eq_abs] using h
  intro x hx
  exact (hbound x hx).trans
    (reciprocalGenusGrid_interval_bound (fun x => P.eval x) G hG M C hC hBdd hZero hGrid hLip)

end WP.V5.Spectral
