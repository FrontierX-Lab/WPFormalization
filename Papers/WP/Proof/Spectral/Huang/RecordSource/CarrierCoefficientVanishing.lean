import Papers.WP.Proof.Spectral.Huang.WeakFibreCutoff
import Papers.WP.Proof.Spectral.Huang.Nonsimple.CarrierTypeUniform

/-! Exact coefficient vanishing from record deficits and integrated fibre support. -/

noncomputable section
universe u v w
namespace WP.V5.Spectral.RecordsProof
open WP WP.External WP.V5.Spectral.RetainedProof Finset MeasureTheory

/-- The record Euler deficit gives the source j < m vanishing on the whole length space. -/
theorem retained_kernel_below_complexity {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {k : ℕ} (p : CarrierPattern k) (n h a R j : ℕ) (hst : 3 ≤ 2 * h + a + k)
    (hj : j < carrierComplexity h a k) (x : Fin k → ℝ) :
    retainedKernelCoefficient G p n h a R j x = 0 := by
  classical
  unfold retainedKernelCoefficient
  apply sum_eq_zero
  intro r _hr
  have hm := record_complexity_le_deficit r.val hst
  have hd : ¬r.val.val.deficit h a ≤ j := by omega
  simp only [ite_eq_right hd, mul_zero]

/-- The exact finite carrier coefficient with the literal 1/k! pattern sum
vanishes below complexity for every record order R and support cutoff T. -/
theorem carrier_coefficient_below_complexity {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
    (h a k : ℕ) (hs : Stable h (a + k)) (n R j : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (hj : j < carrierComplexity h a k) :
    actualCarrierCoefficient G A h a k hs n R j f T = 0 := by
  have hst : 3 ≤ 2 * h + a + k := by unfold Stable at hs; omega
  unfold actualCarrierCoefficient
  have hz (p : CarrierPattern k) : actualPatternCoefficient G A h a k hs p n R j f T = 0 := by
    unfold actualPatternCoefficient
    simp only [retained_kernel_below_complexity G p n h a R j hst hj, mul_zero, integral_zero]
  simp only [hz, sum_const_zero, mul_zero]

/-- Above the source (3.32) cutoff each fibre vanishes almost everywhere.
This suffices for the exact integrated carrier coefficient. -/
theorem carrier_coefficient_above_support {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    (H : HyperbolicCurveGeometry.{u, v, w} G) (A : HuangCarrierGeometry G H)
    (h a k : ℕ) (hs : Stable h (a + k)) (n R j : ℕ) (f : ℝ → ℝ) (T B : ℝ)
    (hk : 1 ≤ k) (hf : HuangTest f T B) (hm : 2 * T / Real.pi < (carrierComplexity h a k : ℝ)) :
    actualCarrierCoefficient G A h a k hs n R j f T = 0 := by
  unfold actualCarrierCoefficient
  have hp (p : CarrierPattern k) : actualPatternCoefficient G A h a k hs p n R j f T = 0 := by
    unfold actualPatternCoefficient
    apply integral_eq_zero_of_ae
    filter_upwards [edge_fibre_above_support_ae G H A hs hk p f T B hf hm] with y hy
    change edgeFibre A h a k hs p f T y = 0 at hy
    simp [hy]
  simp only [hp, sum_const_zero, mul_zero]

end WP.V5.Spectral.RecordsProof
