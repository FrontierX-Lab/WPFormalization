import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MergerKernel

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem mergerSeries_exact_norm_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 Amax : ℝ) (hC1 : 0 ≤ C1) (hAmax : 0 ≤ Amax)
    (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (hA : ‖kernelA kernelReferenceRoot z‖ ≤ Amax) (j : ℕ)
    (F : ComplexCanonical.HierarchyJet) (e c : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c)
    (hc0 : ∀ p, constantCoeff (F.cusp p) = 1)
    (hprofile : ∀ i ≤ j, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ j, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i c)
    (t : ℕ) (d : List ℕ) :
    ‖PowerSeries.coeff (j+1) (ComplexCanonical.mergerSeries kernelReferenceRoot z F t d)‖ ≤
      2*C1*Amax*profileOrderWeight (M : ℝ) (j+1) (t::d)^(2*j+1)*
        PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*e)) := by
  let S := profileOrderWeight (M : ℝ) (j+1) (t::d)
  let a : PowerSeries ℂ := ((1-C 1*PowerSeries.X : PowerSeries ℂ)⁻¹)*complexityShift 1 (F.cusp d.length)
  let L : ℕ → ℕ → PowerSeries ℂ := fun k l => if 1 ≤ t+d[k]!+l then
    C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
      complexityShift 1 (F.profile (mergerProfile t d l k)) else 0
  let H : PowerSeries ℂ := ∑ k ∈ Finset.range d.length,
    C (2*(d[k]! : ℂ)+1)*ComplexCanonical.coefficientSum (L k)
  let B := PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*e))
  have hB : 0 ≤ B := coeff_mul_nonneg exp_coeff_nonneg (coeff_mul_nonneg hc he) j
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hS0 : 0 ≤ S := by dsimp [S, profileOrderWeight]; positivity
  by_cases hd : 1 ≤ d.length
  · have hsum : a*H = ∑ k ∈ Finset.range d.length,
        C (2*(d[k]! : ℂ)+1)*(a*ComplexCanonical.coefficientSum (L k)) := by
      dsimp [H]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hpoint (k : ℕ) (hk : k ∈ Finset.range d.length) :
        ‖PowerSeries.coeff j (a*ComplexCanonical.coefficientSum (L k))‖ ≤ C1*S^(2*j)*B := by
      exact merger_kernel_joint_exact Ω M hM C1 hmom z hz (j+1) j t (by omega) d k
        (Finset.mem_range.mp hk) F e c he hc (hc0 d.length) hprofile hcusp
    have hH : ‖PowerSeries.coeff j (a*H)‖ ≤ 2*C1*S^(2*j+1)*B := by
      rw [hsum, map_sum]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ k ∈ Finset.range d.length, (2*(d[k]! : ℝ)+1)*(C1*S^(2*j)*B) := by
          apply Finset.sum_le_sum
          intro k hk
          rw [PowerSeries.coeff_C_mul, norm_mul]
          have hfac : 2*(d[k]! : ℂ)+1 = ((2*d[k]!+1 : ℕ) : ℂ) := by push_cast; rfl
          rw [hfac, Complex.norm_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          exact mul_le_mul_of_nonneg_left (hpoint k hk) (by positivity)
        _ = (∑ k ∈ Finset.range d.length, (2*(d[k]! : ℝ)+1))*(C1*S^(2*j)*B) :=
          (Finset.sum_mul (Finset.range d.length) (fun k => (2*(d[k]! : ℝ)+1)) (C1*S^(2*j)*B)).symm
        _ ≤ (2*S)*(C1*S^(2*j)*B) := mul_le_mul_of_nonneg_right
          (by simpa only [S] using merger_count_le_order_weight (M : ℝ) hM0 (j+1) t d)
          (mul_nonneg (mul_nonneg hC1 (pow_nonneg hS0 _)) hB)
        _ = _ := by rw [pow_succ]; ring
    have hser : ComplexCanonical.mergerSeries kernelReferenceRoot z F t d =
        C (kernelA kernelReferenceRoot z)*(PowerSeries.X^1*(a*H)) := by
      dsimp [ComplexCanonical.mergerSeries, H, L, a, mergerProfile]
      unfold ComplexCanonical.shiftVariable
      ring
    rw [hser, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul, norm_mul]
    have hh := mul_le_mul hA hH (norm_nonneg _) hAmax
    exact hh.trans_eq (by dsimp [S]; ring)
  · have hnil : d=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hnil]
    simp only [ComplexCanonical.mergerSeries, List.length_nil, Finset.range_zero,
      Finset.sum_empty, mul_zero, map_zero, norm_zero]
    have hw : 0 ≤ profileOrderWeight (M : ℝ) (j+1) (t::[])^(2*j+1) := by
      unfold profileOrderWeight
      positivity
    exact mul_nonneg (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ)≤2) hC1) hAmax) hw) hB

end WP.V5.PolynomialCertificate.Completion
