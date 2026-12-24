import Papers.WP.Proof.Spectral.Chebyshev.BasisBounds

/-! Smooth shifted Chebyshev approximation, approved by Root
in _out/v5-task2/root-source-review/smooth-chebyshev.md. Independent primary:
Trefethen, SIAM Review 50(2008), pp74--76, Theorem4.2, eqs4.4--4.6;
complete finite-order/low-frequency/closed-endpoint/sSup derivation pinned in
_out/v5-task2/dense_geometry/smooth-chebyshev-classical-review/REPORT.md.
Fourier integration by parts and termwise differentiation yield the finite-order scalar bound. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.Chebyshev.Classical

open Set

/-- On a closed interval, summable derivative majorants pass a pointwise smooth series
identity to all derivatives. Differentiate on the interior and use continuity at the endpoints. -/
theorem iteratedDeriv_eq_tsum_on_Icc {a : ℝ} (ha : 0 < a) {m : ℕ}
    {ξ : ℝ → ℝ} (hξ : ContDiff ℝ (⊤ : ℕ∞) ξ)
    {φ : ℕ → ℝ → ℝ} (hφ : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j))
    (hEq : EqOn ξ (fun x => ∑' j, φ j x) (Icc 0 a))
    {v : ℕ → ℕ → ℝ} (hSum : ∀ k ≤ m, Summable (v k))
    (hBound : ∀ k ≤ m, ∀ j x, x ∈ Icc (0 : ℝ) a →
      ‖iteratedDeriv k (φ j) x‖ ≤ v k j) :
    ∀ k ≤ m, EqOn (iteratedDeriv k ξ)
      (fun x => ∑' j, iteratedDeriv k (φ j) x) (Icc 0 a) := by
  have hx₀ : a / 2 ∈ Ioo (0 : ℝ) a := ⟨by linarith, by linarith⟩
  have hInterior : ∀ k ≤ m, EqOn (iteratedDeriv k ξ)
      (fun x => ∑' j, iteratedDeriv k (φ j) x) (Ioo 0 a) := by
    intro k
    induction k with
    | zero =>
      intro _
      simpa only [iteratedDeriv_zero] using hEq.mono Ioo_subset_Icc_self
    | succ k ih =>
      intro hk x hx
      have hkm := (Nat.le_succ k).trans hk
      have ht : EqOn (iteratedDeriv k ξ)
          (fun x => ∑' j, iteratedDeriv k (φ j) x) (Ioo 0 a) := ih hkm
      have hBase : Summable (fun j => iteratedDeriv k (φ j) (a / 2)) :=
        .of_norm_bounded (hSum k hkm)
          (fun j => hBound k hkm j _ (Ioo_subset_Icc_self hx₀))
      have hDiff j y (_ : y ∈ Ioo (0 : ℝ) a) :
          HasDerivAt (iteratedDeriv k (φ j)) (iteratedDeriv (k + 1) (φ j) y) y := by
        rw [iteratedDeriv_succ]
        exact ((hφ j).differentiable_iteratedDeriv k (mod_cast ENat.natCast_lt_top k) y).hasDerivAt
      have hSeries := hasDerivAt_tsum_of_isPreconnected (hSum (k + 1) hk)
        isOpen_Ioo isPreconnected_Ioo hDiff
        (fun j y hy => hBound (k + 1) hk j y (Ioo_subset_Icc_self hy))
        hx₀ hBase hx
      change iteratedDeriv (k + 1) ξ x = _
      rw [iteratedDeriv_succ]
      exact (ht.deriv isOpen_Ioo hx).trans hSeries.deriv
  intro k hk
  have hContinuous : ContinuousOn
      (fun x => ∑' j, iteratedDeriv k (φ j) x) (Icc 0 a) :=
    continuousOn_tsum (fun j => ((hφ j).continuous_iteratedDeriv k (by simp)).continuousOn)
      (hSum k hk) (hBound k hk)
  exact (hInterior k hk).of_subset_closure
    (hξ.continuous_iteratedDeriv k (by simp)).continuousOn hContinuous
    Ioo_subset_Icc_self (by rw [closure_Ioo ha.ne])

/-- The inverse-square majorant is summable including its first, finite term. -/
theorem summable_shifted_inverse_square :
    Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
  ((Real.summable_one_div_nat_pow (p := 2)).mpr (by omega)).comp_injective
    (fun _ _ h => Nat.add_right_cancel h)

/-- A tail dominated by a power K+2 has the required Q^(-K) factor.
The constant is a single summable inverse-square series, independent of K and Q. -/
theorem norm_tsum_shifted_tail_le (K Q : ℕ) (hQ : 1 ≤ Q) (M : ℝ) (hM : 0 ≤ M)
    {u : ℕ → ℝ} (hU : ∀ j, Q ≤ j → ‖u j‖ ≤ M / (j : ℝ) ^ (K + 2)) :
    ‖∑' n : ℕ, u (n + Q)‖ ≤
      M * (Q : ℝ) ^ (-(K : ℤ)) * ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  let B : ℝ := M / (Q : ℝ) ^ K
  have hM' : 0 ≤ B := by dsimp only [B]; positivity
  have ht : ∀ n : ℕ, ‖u (n + Q)‖ ≤ B * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    have hq : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hqn : (Q : ℝ) ≤ ((n + Q : ℕ) : ℝ) := by
      exact_mod_cast (show Q ≤ n + Q by omega)
    have hnn : ((n + 1 : ℕ) : ℝ) ≤ ((n + Q : ℕ) : ℝ) := by
      exact_mod_cast (show n + 1 ≤ n + Q by omega)
    have hfirst : M / ((n + Q : ℕ) : ℝ) ^ K ≤ B :=
      div_le_div_of_nonneg_left hM (pow_pos hq K) (pow_le_pow_left₀ hq.le hqn K)
    have hsecond : 1 / ((n + Q : ℕ) : ℝ) ^ 2 ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hn 2) (pow_le_pow_left₀ hn.le hnn 2)
    calc
      ‖u (n + Q)‖ ≤ M / ((n + Q : ℕ) : ℝ) ^ (K + 2) := hU _ (by omega)
      _ = M / ((n + Q : ℕ) : ℝ) ^ K * (1 / ((n + Q : ℕ) : ℝ) ^ 2) := by
        simp only [pow_add, div_eq_mul_inv, mul_inv, one_mul] <;> ring
      _ ≤ B * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
        mul_le_mul hfirst hsecond (by positivity) hM'
  have hT := tsum_of_norm_bounded (summable_shifted_inverse_square.mul_left B).hasSum ht
  simpa only [tsum_mul_left, B, div_eq_mul_inv, zpow_neg, zpow_natCast] using hT

/-- The same power controls the error of a finite initial segment. -/
theorem abs_sum_range_sub_tsum_le (K Q : ℕ) (hQ : 1 ≤ Q) (M : ℝ) (hM : 0 ≤ M)
    {u : ℕ → ℝ} (hSummable : Summable u)
    (hU : ∀ j, Q ≤ j → ‖u j‖ ≤ M / (j : ℝ) ^ (K + 2)) :
    |(∑ j ∈ Finset.range Q, u j) - ∑' j, u j| ≤
      M * (Q : ℝ) ^ (-(K : ℤ)) * ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  rw [← hSummable.sum_add_tsum_nat_add Q]
  have hEq : ((∑ j ∈ Finset.range Q, u j) -
      ((∑ j ∈ Finset.range Q, u j) + ∑' n, u (n + Q))) = -(∑' n, u (n + Q)) := by
    abel
  rw [hEq, abs_neg, ← Real.norm_eq_abs]
  exact norm_tsum_shifted_tail_le K Q hQ M hM hU

end WP.V5.Spectral.Chebyshev.Classical

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.Chebyshev.Classical

open Set Polynomial
open WP.V5.Task2.CriticalMoving
open scoped Polynomial

private theorem iteratedDeriv_shiftedChebyshevTruncation (a : ℝ) (ξ : ℝ → ℝ)
    (Q k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y => (shiftedChebyshevTruncation a ξ Q).eval y) x =
      ∑ j ∈ Finset.range Q, iteratedDeriv k (fun y => (shiftedChebyshevTerm a ξ j).eval y) x := by
  have hEval : (fun y => (shiftedChebyshevTruncation a ξ Q).eval y) =
      (fun y => ∑ j ∈ Finset.range Q, (shiftedChebyshevTerm a ξ j).eval y) := by
    funext y
    simp only [shiftedChebyshevTruncation, Polynomial.eval_finsetSum, shiftedChebyshevTerm]
  rw [hEval]
  have hk : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  exact iteratedDeriv_fun_sum (fun j _ => (shiftedChebyshevTerm_smooth a ξ j).contDiffAt.of_le hk)

/-- The uniform approximation using the actual series identity on the physical
interval. The proof handles every finite derivative and both endpoints. -/
private theorem approximation_of_shiftedChebyshev_series (a : ℝ) (ha : 0 < a) (K m : ℕ)
    (hReconstruct : ∀ ξ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ →
      EqOn ξ (fun x => ∑' j, (shiftedChebyshevTerm a ξ j).eval x) (Icc 0 a)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ → ∀ Q : ℕ, 1 ≤ Q →
      compactDerivativeNorm a m
        (fun x => (shiftedChebyshevTruncation a ξ Q).eval x - ξ x) ≤
      C * (Q : ℝ) ^ (-(K : ℤ)) * compactDerivativeNorm a (K + 2 * m + 2) ξ := by
  let S := ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℝ) ^ 2
  have hS : 0 < S := summable_shifted_inverse_square.tsum_pos (fun _ => by positivity)
    0 (by norm_num)
  let A := shiftedChebyshevBound a K m
  have hA : 0 < A := shiftedChebyshevBound_pos a K m
  refine ⟨A * S, mul_pos hA hS, ?_⟩
  intro ξ hξ Q hQ
  let R := K + 2 * m + 2
  let M := compactDerivativeNorm a R ξ
  have hM : 0 ≤ M := (abs_nonneg _).trans
    (compactDerivativeNorm_ge a R ξ hξ (i := 0) (Nat.zero_le R) (x := 0) ⟨le_rfl, ha.le⟩)
  let W := A * M
  have hW : 0 ≤ W := mul_nonneg hA.le hM
  let Φ (j : ℕ) (x : ℝ) := (shiftedChebyshevTerm a ξ j).eval x
  let v (k j : ℕ) : ℝ :=
    if j = 0 then |shiftedChebyshevCoefficient a ξ 0| * ((2 / a) ^ k * (0 : ℝ) ^ (2 * k))
    else W / (j : ℝ) ^ (K + 2)
  have hSum (k : ℕ) : Summable (v k) := by
    apply (summable_nat_add_iff 1).mp
    apply Summable.of_nonneg_of_le
      (f := fun n : ℕ => W * (1 / ((n + 1 : ℕ) : ℝ) ^ 2))
    · intro n
      simp only [v, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]
      positivity
    · intro n
      simp only [v, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, mul_one_div]
      have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have hnOne : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ n + 1 by omega)
      exact div_le_div_of_nonneg_left hW (pow_pos hn _)
        (pow_le_pow_right₀ hnOne (by omega))
    · exact summable_shifted_inverse_square.mul_left W
  have hPointBound (k : ℕ) (hk : k ≤ m) (j : ℕ) (x : ℝ) (hx : x ∈ Icc 0 a) :
      ‖iteratedDeriv k (Φ j) x‖ ≤ v k j := by
    cases j with
    | zero =>
      rw [Real.norm_eq_abs]
      simp only [Φ, shiftedChebyshevTerm, Polynomial.eval_mul, Polynomial.eval_C,
        iteratedDeriv_const_mul_field, abs_mul, v, ite_eq_left rfl]
      simpa only [Nat.cast_zero] using
        mul_le_mul_of_nonneg_left (shifted_basis_derivative_le a ha 0 k hx)
          (abs_nonneg (shiftedChebyshevCoefficient a ξ 0))
    | succ j =>
      simp only [v, Nat.succ_ne_zero, ite_false]
      exact shiftedChebyshevTerm_derivative_le a ha K m ξ hξ hk (Nat.succ_pos j) hx
  have hSeries := iteratedDeriv_eq_tsum_on_Icc ha hξ (shiftedChebyshevTerm_smooth a ξ)
    (hReconstruct ξ hξ) (fun k _ => hSum k) hPointBound
  have hSmoothTrunc : ContDiff ℝ (⊤ : ℕ∞) (fun x => (shiftedChebyshevTruncation a ξ Q).eval x) := by
    simpa using (shiftedChebyshevTruncation a ξ Q).contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  apply csSup_le
  · exact ⟨_, ⟨0, Nat.zero_le m, 0, ⟨le_rfl, ha.le⟩, rfl⟩⟩
  · rintro _ ⟨k, hk, x, hx, rfl⟩
    have hkTop : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
    rw [iteratedDeriv_fun_sub (hSmoothTrunc.contDiffAt.of_le hkTop) (hξ.contDiffAt.of_le hkTop),
      iteratedDeriv_shiftedChebyshevTruncation, hSeries k hk hx]
    have hSummable : Summable (fun j => iteratedDeriv k (Φ j) x) :=
      .of_norm_bounded (hSum k) (fun j => hPointBound k hk j x hx)
    have hTail := abs_sum_range_sub_tsum_le K Q hQ W hW hSummable (fun j hj =>
      shiftedChebyshevTerm_derivative_le a ha K m ξ hξ hk (by omega) hx)
    calc
      _ ≤ W * (Q : ℝ) ^ (-(K : ℤ)) * S := hTail
      _ = (A * S) * (Q : ℝ) ^ (-(K : ℤ)) * M := by dsimp [W]; ring

end WP.V5.Spectral.Chebyshev.Classical

namespace WP.V5.Spectral.Chebyshev.Classical

open Set WP.V5.Task2.CriticalMoving

/-- For the literal cosine projection (degree Q-1), C depends only on a,K,m.
Includes Q=1, K=0, m=0, zero norm, and both closed interval endpoints.
No boundary jet vanishing or second ordinary input is assumed. -/
theorem smooth_chebyshev_approximation (a : ℝ) (ha : 0 < a) (K m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ξ → ∀ Q : ℕ, 1 ≤ Q →
      compactDerivativeNorm a m
          (fun x => (shiftedChebyshevTruncation a ξ Q).eval x - ξ x) ≤
        C * (Q : ℝ) ^ (-(K : ℤ)) * compactDerivativeNorm a (K + 2 * m + 2) ξ := by
  apply approximation_of_shiftedChebyshev_series a ha K m
  intro ξ hξ x hx
  have hSum := shiftedChebyshevCoefficient_hasSum_basis a ha ξ hξ hx
  have hAffine : (2 / a) * x - 1 = 2 * x / a - 1 := by ring
  have hTerm (j : ℕ) : (shiftedChebyshevTerm a ξ j).eval x =
      shiftedChebyshevCoefficient a ξ j *
        (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (2 * x / a - 1) := by
    simp only [shiftedChebyshevTerm, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, hAffine]
  simpa only [hTerm] using hSum.tsum_eq.symm

end WP.V5.Spectral.Chebyshev.Classical
