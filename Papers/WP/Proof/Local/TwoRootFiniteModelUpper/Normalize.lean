import Papers.WP.Proof.Local.TwoRootKernelLimit.Numeric

/-! Exact normalization on the original physical length measure, including
zero cusp volume or n=0. No probability or positivity result is assumed. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
universe u v
namespace WP.V5.Stage1.PairModelUpper
open WP.External WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- Pulling out the actual total source normalization is an exact NN
identity even at zero denominator: the real reciprocal is then zero on
both sides. No artificial root-volume positivity premise is needed. -/
theorem normalized_physical_integral (g n r : ℕ) (W : ℝ)
    (wt : PositiveLengths r→ℝ≥0∞) (K : PositiveLengths r→ℝ) :
    ENNReal.ofReal ((cuspVolume G g n*(n : ℝ)^2)⁻¹)*
      (∫⁻x : PositiveLengths r,wt x*ENNReal.ofReal (K x)*∏i,ENNReal.ofReal (x.val i)
        ∂positiveLengthMeasure.restrict (physicalBox r W))=
    (∫⁻x : PositiveLengths r,wt x*ENNReal.ofReal ((K x/cuspVolume G g n)/(n : ℝ)^2)*
      ∏i,ENNReal.ofReal (x.val i) ∂positiveLengthMeasure.restrict (physicalBox r W)):=by
  have hC : 0≤(cuspVolume G g n*(n : ℝ)^2)⁻¹:=
    inv_nonneg.mpr (mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [] with x
  have hreal : (cuspVolume G g n*(n : ℝ)^2)⁻¹*K x=(K x/cuspVolume G g n)/(n : ℝ)^2:=by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hNN : ENNReal.ofReal ((cuspVolume G g n*(n : ℝ)^2)⁻¹)*ENNReal.ofReal (K x)=
      ENNReal.ofReal ((K x/cuspVolume G g n)/(n : ℝ)^2):=by
    rw [←ENNReal.ofReal_mul hC,hreal]
  calc
    _=wt x*(ENNReal.ofReal ((cuspVolume G g n*(n : ℝ)^2)⁻¹)*ENNReal.ofReal (K x))*
        ∏i,ENNReal.ofReal (x.val i):=by ac_rfl
    _=_:=by rw [hNN]

end WP.V5.Stage1.PairModelUpper
