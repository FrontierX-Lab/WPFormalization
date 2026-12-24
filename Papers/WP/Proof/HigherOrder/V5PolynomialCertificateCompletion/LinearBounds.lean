import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.MergerBounds
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.HandleBounds
import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.SeparatingBounds

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.ComplexCanonical WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem linearSeries_exact_norm_bound (Ω : Set ℂ) (M : ℕ) (hM : 1 ≤ M)
    (C1 Amax : ℝ) (hC1 : 0 ≤ C1) (hAmax : 0 ≤ Amax)
    (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (hA : ‖kernelA kernelReferenceRoot z‖ ≤ Amax) (j : ℕ)
    (F : ComplexCanonical.HierarchyJet) (e c g : WP.HigherOrder.Series)
    (he : ∀ i, 0 ≤ PowerSeries.coeff i e) (hc : ∀ i, 0 ≤ PowerSeries.coeff i c)
    (hg : ∀ i, 0 ≤ PowerSeries.coeff i g) (hgc : constantCoeff g = 1)
    (hc0 : ∀ p, constantCoeff (F.cusp p) = 1) (hg0 : ∀ p, constantCoeff (F.genus p) = 1)
    (hprofile : ∀ i ≤ j, ∀ v : List ℕ, 1 ≤ v.length →
      ‖PowerSeries.coeff i (F.profile v)‖ ≤ profileOrderWeight (M : ℝ) i v^(2*i)*PowerSeries.coeff i e)
    (hcusp : ∀ i ≤ j, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.cusp p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i c)
    (hgenus : ∀ i ≤ j, ∀ p : ℕ, 1 ≤ p →
      ‖PowerSeries.coeff i (F.genus p)‖ ≤ scalarOrderWeight (M : ℝ) i p^(2*i)*PowerSeries.coeff i g)
    (t : ℕ) (d : List ℕ) :
    ‖PowerSeries.coeff (j+1) (ComplexCanonical.mergerSeries kernelReferenceRoot z F t d +
      ComplexCanonical.nonseparatingSeries kernelReferenceRoot z F t d)‖ ≤
      (4*C1*Amax)*profileOrderWeight (M : ℝ) (j+1) (t::d)^(2*j+1)*
        PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*g*e)) := by
  have hE := coeff_mul_nonneg exp_coeff_nonneg (coeff_mul_nonneg hc he)
  have hOne : ∀ i, 0 ≤ PowerSeries.coeff i (1 : WP.HigherOrder.Series) := by
    intro i
    rw [PowerSeries.coeff_one]
    split_ifs <;> norm_num
  have hOneg : ∀ i, PowerSeries.coeff i (1 : WP.HigherOrder.Series) ≤ PowerSeries.coeff i g := by
    intro i
    by_cases hi : i=0
    · subst i; simp [PowerSeries.coeff_zero_eq_constantCoeff, hgc]
    · simpa only [PowerSeries.coeff_one, ite_eq_right hi] using hg i
  have hcoeff := coeff_mul_mono hE hOne (fun _ => le_rfl) hOneg j
  have hprod : ((PowerSeries.exp ℝ)*(c*e))*g = (PowerSeries.exp ℝ)*(c*g*e) := by ring
  rw [mul_one, hprod] at hcoeff
  have hm := mergerSeries_exact_norm_bound Ω M hM C1 Amax hC1 hAmax hmom z hz hA j F e c
    he hc hc0 hprofile hcusp t d
  have hh := nonseparatingSeries_exact_norm_bound Ω M hM C1 Amax hC1 hAmax hmom z hz hA j F e c g
    he hc hg hc0 hg0 hprofile hcusp hgenus t d
  have hpref : 0 ≤ 2*C1*Amax*profileOrderWeight (M : ℝ) (j+1) (t::d)^(2*j+1) := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) hC1) hAmax)
      (by unfold profileOrderWeight; positivity)
  rw [map_add]
  calc
    _ ≤ ‖PowerSeries.coeff (j+1) (ComplexCanonical.mergerSeries kernelReferenceRoot z F t d)‖+
        ‖PowerSeries.coeff (j+1) (ComplexCanonical.nonseparatingSeries kernelReferenceRoot z F t d)‖ := norm_add_le _ _
    _ ≤ 2*C1*Amax*profileOrderWeight (M : ℝ) (j+1) (t::d)^(2*j+1)*
          PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*g*e)) +
        2*C1*Amax*profileOrderWeight (M : ℝ) (j+1) (t::d)^(2*j+1)*
          PowerSeries.coeff j ((PowerSeries.exp ℝ)*(c*g*e)) :=
      add_le_add (hm.trans (mul_le_mul_of_nonneg_left hcoeff hpref)) hh
    _ = _ := by ring

end WP.V5.PolynomialCertificate.Completion
