import Papers.WP.Proof.HigherOrder.V5SingleWeightShift
import Papers.WP.Proof.HigherOrder.V5ExponentialHandle
import Papers.WP.Proof.HigherOrder.V5ExponentialSeparating

/-! The two actual path contributions fit the same single parent weight.
A common positive child exponent avoids an artificial a'=0 endpoint. -/
set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open PowerSeries

lemma actual_profile_path_normalization (P : PsiTheory) (R : ℂ → ℂ) (z : ℂ)
    (F : ComplexCanonical.HierarchyJet) (N : ℕ) (d : List ℕ) (M a σ₀ AL AS QL QS : ℝ)
    (hN : 1 ≤ N) (hd : 1 ≤ d.length) (hM : 2 ≤ M) (ha : 0 < a) (haM : a ≤ M)
    (hσ₀ : 0 < σ₀) (hAL : 0 ≤ AL) (hAS : 0 ≤ AS) (hQL : 0 ≤ QL) (hQS : 0 ≤ QS)
    (hlinear : ∀ i ∈ Finset.range d.length, ∀ t ∈ Finset.range d[i]!,
      let v := beforeCoordinate d i t
      ‖PowerSeries.coeff N (ComplexCanonical.mergerSeries R z F v[i]! (v.eraseIdx i) +
        ComplexCanonical.nonseparatingSeries R z F v[i]! (v.eraseIdx i))‖ ≤
        AL * (exponentialOrderScale M a d.length N + 1) ^ (N - 1) * QL *
          (2 * (v.sum : ℝ) + d.length + 1) * Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * v.sum))
    (hseparating : ∀ i ∈ Finset.range d.length, ∀ t ∈ Finset.range d[i]!,
      let v := beforeCoordinate d i t
      ‖PowerSeries.coeff N (ComplexCanonical.separatingSeries P R z F N v[i]! (v.eraseIdx i))‖ ≤
        AS * exponentialOrderScale M a d.length N ^ N * QS * Real.exp ((σ₀ + a) * v.sum)) :
    ‖ComplexCanonical.profileAtOrder P R z F N d‖ ≤
      exponentialOrderScale M a d.length N ^ N * Real.exp ((σ₀ + a) * d.sum) *
        ((12 * AL * Real.exp 1 / (Real.exp σ₀ - 1)) * QL + (AS / (Real.exp σ₀ - 1)) * QS) := by
  let Z := exponentialOrderScale M a d.length N
  let den := Real.exp σ₀ - 1
  have hZ : 0 < Z := exponentialOrderScale_pos (by linarith) ha hN
  have hden : 0 < den := sub_pos.mpr (Real.one_lt_exp_iff.mpr hσ₀)
  have hσL : σ₀ ≤ σ₀ + a * N / (N + 1 : ℕ) := le_add_of_nonneg_right (by positivity)
  have hσ : σ₀ ≤ σ₀ + a := by linarith
  have hb := profileAtOrder_split_exponential_path_bound P R z F N d
    (AL * (Z + 1) ^ (N - 1) * QL) (AS * Z ^ N * QS)
    σ₀ (σ₀ + a * N / (N + 1 : ℕ)) (σ₀ + a) (by positivity) (by positivity)
    hσ₀ hσL hσ hlinear hseparating
  have hg := normalized_common_child_path_gap (D := d.sum) ha hM hd hN
  have hpow := parent_add_one_pow_bound (p := d.length) (j := N) (k := N - 1)
    (by linarith : 0 < M) ha hN (Nat.sub_le _ _)
  have hexp : Real.exp (a / M) ≤ Real.exp 1 := Real.exp_le_exp.mpr
    ((div_le_one (by linarith : 0 < M)).mpr haM)
  have hpow' : (Z + 1) ^ (N - 1) ≤ Z ^ (N - 1) * Real.exp 1 :=
    hpow.trans (mul_le_mul_of_nonneg_left hexp (pow_nonneg hZ.le _))
  have hexps : Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * d.sum) =
      Real.exp ((σ₀ + a) * d.sum) * Real.exp (-(a - a * N / (N + 1 : ℕ)) * d.sum) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hbudget : (Z + 1) ^ (N - 1) *
      (((d.sum : ℝ) + d.length + 1) * Real.exp (-(a - a * N / (N + 1 : ℕ)) * d.sum)) ≤
        (Z ^ (N - 1) * Real.exp 1) * (6 * Z) :=
    mul_le_mul hpow' hg (by positivity) (by positivity)
  have hZN : Z ^ N = Z ^ (N - 1) * Z := by
    rw [← pow_succ, Nat.sub_add_cancel hN]
  calc
    _ ≤ (AL * (Z + 1) ^ (N - 1) * QL) *
        (2 * ((d.sum : ℝ) + d.length + 1) / den * Real.exp ((σ₀ + a * N / (N + 1 : ℕ)) * d.sum)) +
        (AS * Z ^ N * QS) * (Real.exp ((σ₀ + a) * d.sum) / den) := hb
    _ = (2 * AL * QL / den * Real.exp ((σ₀ + a) * d.sum)) *
        ((Z + 1) ^ (N - 1) * (((d.sum : ℝ) + d.length + 1) *
          Real.exp (-(a - a * N / (N + 1 : ℕ)) * d.sum))) +
        (AS * Z ^ N * QS) * (Real.exp ((σ₀ + a) * d.sum) / den) := by rw [hexps]; ring
    _ ≤ (2 * AL * QL / den * Real.exp ((σ₀ + a) * d.sum)) *
        ((Z ^ (N - 1) * Real.exp 1) * (6 * Z)) +
        (AS * Z ^ N * QS) * (Real.exp ((σ₀ + a) * d.sum) / den) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hbudget (by positivity)
      · exact le_rfl
    _ = _ := by change _ = Z ^ N * _ * _; rw [hZN]; ring

#print axioms actual_profile_path_normalization

end WP.HigherOrder.V5
