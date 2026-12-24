import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelPrefix
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators

noncomputable section
set_option autoImplicit false
universe u v

namespace WP.V5.Spectral.RetainedProof
open WP WP.External Polynomial Finset

/-- The original separating kernel coefficient is polynomial when the single
shifted large-side coefficient is. The actual ordered endpoint census is
fixed, and an unavailable endpoint has zero falling factorial. -/
theorem separatingKernelCoefficient_cusp_polynomial_of_shifted {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (R j : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hShifted : ∀ (H₀ δ a k i : ℕ) (y : Fin k → ℝ),
      1 ≤ k → 1 ≤ δ → 2 * H₀ + a = δ + k → (∀ l, 0 ≤ y l) →
      ∃ q : Polynomial ℝ, q.natDegree ≤ i ∧ ∀ n : ℕ, a ≤ n →
        q.eval (n : ℝ) = localShiftedCoefficient G n H₀ δ (n - a) k y i) :
    ∃ q : Polynomial ℝ, q.natDegree ≤ j + 1 ∧
      ∀ n : ℕ, q.eval (n : ℝ) = separatingKernelCoefficient G n R j x := by
  classical
  let a (e : OrderedRetainedEndpoint R) : ℕ := e.2.val.2
  let h (e : OrderedRetainedEndpoint R) : ℕ := e.2.val.1
  let δ (e : OrderedRetainedEndpoint R) := 2 * h e + a e - 1
  let small (e : OrderedRetainedEndpoint R) : ℝ :=
    wpVolume G (h e) (a e + 1) (Fin.append (fun _ => 0) (fun _ : Fin 1 => x))
  have hstable (e : OrderedRetainedEndpoint R) : 3 ≤ 2 * h e + a e + 1 := e.2.property.1
  have hLocal (e : OrderedRetainedEndpoint R) := hShifted (h e) (δ e) (a e) 1 (j - δ e)
    (fun _ => x) le_rfl (by dsimp [δ]; have := hstable e; omega)
    (by dsimp [δ]; have := hstable e; omega) (fun _ => hx)
  choose q hq he using hLocal
  let t (e : OrderedRetainedEndpoint R) : Polynomial ℝ :=
    if δ e ≤ j then
      C ((small e / (a e).factorial) * ((8 * Real.pi ^ 2) ^ (δ e))⁻¹) *
        (descPochhammer ℝ (a e) * q e) else 0
  refine ⟨∑ e, t e, natDegree_sum_le_of_forall_le _ _ ?_, ?_⟩
  · intro e _
    by_cases hd : δ e ≤ j
    · simp only [t, ite_eq_left hd]
      have hinner : (descPochhammer ℝ (a e) * q e).natDegree ≤ a e + (j - δ e) := by
        apply natDegree_mul_le.trans
        rw [descPochhammer_natDegree]
        exact Nat.add_le_add_left (hq e) _
      apply natDegree_mul_le.trans
      rw [natDegree_C, zero_add]
      exact hinner.trans (by have := hstable e; dsimp [δ] at *; omega)
    · simp [t, hd]
  · intro n
    rw [eval_finsetSum, separatingKernelCoefficient]
    let available : Finset (OrderedRetainedEndpoint R) := univ.filter fun e => a e ≤ n
    have hAvailable (e : OrderedRetainedEndpoint R) : e ∈ available ↔ a e ≤ n := by simp [available]
    let actual (e : OrderedRetainedEndpoint R) : ℝ :=
      (n.choose (a e) : ℝ) * small e *
        (if δ e ≤ j then ((8 * Real.pi ^ 2) ^ (δ e))⁻¹ *
          localShiftedCoefficient G n (h e) (δ e) (n - a e) 1 (fun _ => x) (j - δ e) else 0)
    change (∑ e, (t e).eval (n : ℝ)) = ∑ e : {e : OrderedRetainedEndpoint R // a e ≤ n}, actual e.val
    rw [← sum_subtype available hAvailable actual, sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases ha : a e ≤ n
    · simp only [ite_eq_left ha]
      by_cases hd : δ e ≤ j
      · simp only [t, actual, ite_eq_left hd, eval_mul, eval_C, he e n ha, Nat.cast_choose_eq_descPochhammer_div]
        ring
      · simp [t, actual, hd]
    · have hn : n < a e := Nat.lt_of_not_ge ha
      simp only [ite_eq_right ha, t]
      split_ifs with hd
      · rw [eval_mul, eval_mul, descPochhammer_eval_coe_nat_of_lt (R := ℝ) hn, zero_mul, mul_zero]
      · exact eval_zero

end WP.V5.Spectral.RetainedProof
