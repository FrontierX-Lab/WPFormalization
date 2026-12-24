import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.LinearJoint

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem merger_kernel_joint_exact (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M) (C1 : ℝ)
    (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (K n t : ℕ) (hn : n+1 ≤ K) (d : List ℕ) (k : ℕ) (hk : k<d.length)
    (F : ComplexCanonical.HierarchyJet) (e c : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c)
    (hc0 : constantCoeff (F.cusp d.length) = 1)
    (hprofile : ∀ i ≤ n, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ n, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i c) :
    let S := profileOrderWeight (M : ℝ) K (t::d)
    let a := ((1-C 1*PowerSeries.X : PowerSeries ℂ)⁻¹)*complexityShift 1 (F.cusp d.length)
    ‖PowerSeries.coeff n (a*ComplexCanonical.coefficientSum (fun l =>
      if 1 ≤ t+d[k]!+l then C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
        complexityShift 1 (F.profile (mergerProfile t d l k)) else 0))‖ ≤
      C1*S^(2*n)*PowerSeries.coeff n ((PowerSeries.exp ℝ)*(c*e)) := by
  let S := profileOrderWeight (M : ℝ) K (t::d)
  let a : PowerSeries ℂ := ((1-C 1*PowerSeries.X : PowerSeries ℂ)⁻¹)*complexityShift 1 (F.cusp d.length)
  let f : ℕ → PowerSeries ℂ := fun l => if 1 ≤ t+d[k]!+l then
    complexityShift 1 (F.profile (mergerProfile t d l k)) else 0
  let B := fun i => PowerSeries.coeff i ((PowerSeries.exp ℝ)*(c*e))
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hS1 : 1 ≤ S := by
    dsimp [S, profileOrderWeight]
    simp only [Nat.cast_add, Nat.cast_one]
    nlinarith [Nat.cast_nonneg (α:=ℝ) t, Nat.cast_nonneg (α:=ℝ) d.sum,
      Nat.cast_nonneg (α:=ℝ) d.length, mul_nonneg hM0 (Nat.cast_nonneg (α:=ℝ) K)]
  have hMj : (M : ℝ)*K ≤ S := by
    dsimp [S, profileOrderWeight]
    linarith [Nat.cast_nonneg (α:=ℝ) (t::d).sum, Nat.cast_nonneg (α:=ℝ) (t::d).length]
  have hKS : (K : ℝ) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_right hM1 (Nat.cast_nonneg (α:=ℝ) K)]
  have hB : ∀ i ≤ n, 0 ≤ B i := fun i hi => coeff_mul_nonneg exp_coeff_nonneg (coeff_mul_nonneg hc he) i
  have ha : constantCoeff a ≠ 0 := by
    simp [a, ComplexCanonical.complexityShift_constant, hc0]
  have hf (i : ℕ) (hi : i ≤ n) (l : ℕ) :
      ‖PowerSeries.coeff i (a*f l)‖ ≤ B i*(S+(l : ℝ)+1)^(2*i+0) := by
    have hSl : (K : ℝ) ≤ S+(l : ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) l]
    have hSl0 : 0 ≤ S+(l : ℝ)+1 := (Nat.cast_nonneg K).trans hSl
    by_cases hguard : 1 ≤ t+d[k]!+l
    · have hpr (q : ℕ) (hq : q ≤ i) :
          ‖PowerSeries.coeff q (F.profile (mergerProfile t d l k))‖ ≤
          (S+(l : ℝ)+1)^(2*q)*PowerSeries.coeff q e := by
        have hlen : (mergerProfile t d l k).length=d.length := by
          simp only [mergerProfile, List.length_cons, List.length_eraseIdx_of_lt hk]
          omega
        have hw := merger_order_weight (M : ℝ) hM0 q K t l k d (by omega) hk hguard
        have hw' : profileOrderWeight (M : ℝ) q (mergerProfile t d l k) ≤ S+(l : ℝ)+1 := by
          dsimp only [S]
          linarith
        exact (hprofile q (by omega) _ (by rw [hlen]; omega)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (by unfold profileOrderWeight; positivity) hw' _) (he q))
      have hcu (q : ℕ) (hq : q ≤ i) :
          ‖PowerSeries.coeff q (F.cusp d.length)‖ ≤
          (S+(l : ℝ)+1)^(2*q)*PowerSeries.coeff q c := by
        have hqK : (q : ℝ) ≤ K := by exact_mod_cast (show q≤K by omega)
        have hm := mul_le_mul_of_nonneg_left hqK hM0
        have hw : scalarOrderWeight (M : ℝ) q d.length ≤ S+(l : ℝ)+1 := by
          dsimp [S, scalarOrderWeight, profileOrderWeight]
          simp only [Nat.cast_add, Nat.cast_one]
          nlinarith [Nat.cast_nonneg (α:=ℝ) (t::d).sum, Nat.cast_nonneg (α:=ℝ) l]
        exact (hcusp q (by omega) d.length (by omega)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
            (by unfold scalarOrderWeight; positivity) hw _) (hc q))
      have hb := merger_joint_shift_bound (F.cusp d.length) (F.profile (mergerProfile t d l k))
        c e (S+(l : ℝ)+1) i K (by omega) hSl hc he hcu hpr
      simpa only [f, ite_eq_left hguard, a, B, Nat.add_zero, mul_assoc, mul_comm, mul_left_comm] using hb
    · simp only [f, ite_eq_right hguard, mul_zero, map_zero, norm_zero]
      exact mul_nonneg (hB i hi) (pow_nonneg hSl0 _)
  have hop := source_weighted_unit_sum_bound Ω M C1 hmom z hz K n 0 (by omega)
    S hS1 hMj a ha f B hB hf
  have heq : (fun l => C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l) =
      (fun l => if 1 ≤ t+d[k]!+l then C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*
        complexityShift 1 (F.profile (mergerProfile t d l k)) else 0) := by
    funext l
    dsimp [f]
    split_ifs <;> simp
  rw [heq] at hop
  exact hop.trans_eq (by dsimp [B, S]; ring)

end WP.V5.PolynomialCertificate.Completion
