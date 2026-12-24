import Papers.WP.Proof.HigherOrder.V5PolynomialCertificateCompletion.GenusActual
import Papers.WP.Proof.HigherOrder.V5CoefficientSumAlgebra

/-! The exact source C1 moment controls actual complex coefficient sums;
there is no extra threshold in M and no enlarged moment constant. -/
set_option maxHeartbeats 3000000
noncomputable section
namespace WP.V5.PolynomialCertificate.Completion
open Set WP.HigherOrder WP.HigherOrder.V5 WP.V5.Task2.HigherOrder
open WP.V5.Task2.HigherOrder.Remaining PowerSeries

theorem source_weighted_coefficient_sum_bound (Ω : Set ℂ) (M : ℕ) (C1 : ℝ)
    (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (j k n : ℕ) (hk : k ≤ 2*j) (S B : ℝ)
    (hS : 1 ≤ S) (hMj : (M : ℝ)*j ≤ S) (hB : 0 ≤ B)
    (f : ℕ → PowerSeries ℂ)
    (hf : ∀ l, ‖PowerSeries.coeff n (f l)‖ ≤ B*(S+(l : ℝ)+1)^k) :
    Summable (fun l => WP.Analysis.complexWeightCoeff kernelReferenceRoot l z *
      PowerSeries.coeff n (f l)) ∧
    ‖PowerSeries.coeff n (ComplexCanonical.coefficientSum
      (fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l))‖ ≤
      C1*B*S^k := by
  have hm := hmom z hz j k hk S hS hMj
  have hs : Summable (fun l : ℕ => (S+(l : ℝ)+1)^k*
      ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖) := by
    simpa only [mul_comm] using hm.1
  have hb : (∑' l : ℕ, (S+(l : ℝ)+1)^k*
      ‖WP.Analysis.complexWeightCoeff kernelReferenceRoot l z‖) ≤ C1*S^k := by
    simpa only [mul_comm] using hm.2.2.1
  have h := weighted_coefficient_tsum_norm_bound
    (fun l => WP.Analysis.complexWeightCoeff kernelReferenceRoot l z) f n k C1 B S
    hB (by linarith) hs hb hf
  refine ⟨h.1, ?_⟩
  simpa only [ComplexCanonical.coefficientSum, PowerSeries.coeff_mk,
    PowerSeries.coeff_C_mul] using h.2

/-- Move a genuine unit factor inside the actual kernel sum after proving
joint summability, retaining the source moment constant at every prefix order. -/
theorem source_weighted_unit_sum_bound (Ω : Set ℂ) (M : ℕ) (C1 : ℝ)
    (hmom : PolynomialMomentControl Ω M C1) (z : ℂ) (hz : z ∈ Ω)
    (j n δ : ℕ) (hn : 2*n+δ ≤ 2*j) (S : ℝ)
    (hS : 1 ≤ S) (hMj : (M : ℝ)*j ≤ S)
    (a : PowerSeries ℂ) (ha : constantCoeff a ≠ 0) (f : ℕ → PowerSeries ℂ)
    (B : ℕ → ℝ) (hB : ∀ i ≤ n, 0 ≤ B i)
    (hf : ∀ i ≤ n, ∀ l, ‖PowerSeries.coeff i (a*f l)‖ ≤
      B i*(S+(l : ℝ)+1)^(2*i+δ)) :
    ‖PowerSeries.coeff n (a*ComplexCanonical.coefficientSum
      (fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l))‖ ≤
      C1*B n*S^(2*n+δ) := by
  let G := fun l => PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*f l
  have halg (l : ℕ) : a*G l =
      PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*(a*f l) := by
    dsimp [G]
    ring
  have hop (i : ℕ) (hi : i ≤ n) := source_weighted_coefficient_sum_bound Ω M C1 hmom z hz
    j (2*i+δ) i (by omega) S (B i) hS hMj (hB i hi) (fun l => a*f l) (hf i hi)
  have hsum (i : ℕ) (hi : i ≤ n) : Summable (fun l => PowerSeries.coeff i (a*G l)) := by
    simpa only [halg, PowerSeries.coeff_C_mul] using (hop i hi).1
  change ‖PowerSeries.coeff n (a*ComplexCanonical.coefficientSum G)‖ ≤ _
  rw [coefficientSum_mul_left_of_unit_joint a ha G n hsum]
  have heq : (fun l => a*G l) = (fun l =>
      PowerSeries.C (WP.Analysis.complexWeightCoeff kernelReferenceRoot l z)*(a*f l)) :=
    funext halg
  rw [heq]
  exact (hop n le_rfl).2

end WP.V5.PolynomialCertificate.Completion
