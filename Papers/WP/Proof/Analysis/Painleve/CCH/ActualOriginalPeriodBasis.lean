import Papers.WP.Proof.Analysis.Painleve.CCH.ActualHatSmallCircleIdentification
import Papers.WP.Proof.Analysis.Painleve.CCH.NativePeriodWronskianValue

/-! The original two actual periods, on the common fixed full parameter domain.
The constant comes from the actual small-circle identification, never from an
independent circle Wronskian or an arbitrary PF second solution. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveActualHat
open Complex Set Filter Metric PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeSmallCircle PainleveNote9FullDomain PainleveNativePeriodBasis
open PainleveNativeNote9Graph
open scoped Topology Matrix

def originalHatWronskian (s : ℂ) : ℂ :=
  positiveNote9Period s * deriv actualHatPeriod s -
    deriv positiveNote9Period s * actualHatPeriod s

def originalHatJetMatrix (s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![positiveNote9Period s, actualHatPeriod s;
    deriv positiveNote9Period s, deriv actualHatPeriod s]

lemma originalJ_analytic : AnalyticOnNhd ℂ positiveNote9Period note9FullDomain := by
  have he : positiveNote9Period = nativeNote9CWPeriod := funext positiveNote9Period_eq
  rw [he]
  exact nativeNote9CWPeriod_analytic_full

lemma originalJ_picard_fuchs {s : ℂ} (hs : s ∈ note9FullDomain) :
    deriv (deriv positiveNote9Period) s +
      (5 / (12 * s * (3 * s + 4))) * positiveNote9Period s = 0 := by
  have he : positiveNote9Period = nativeNote9CWPeriod := funext positiveNote9Period_eq
  rw [he]
  exact nativeNote9CWPeriod_picard_fuchs_full hs

lemma originalHatWronskian_hasDerivAt {s : ℂ} (hs : s ∈ note9FullDomain) :
    HasDerivAt originalHatWronskian 0 s := by
  have hJ := (originalJ_analytic s hs).differentiableAt.hasDerivAt
  have hH := (actualHatPeriod_analytic s hs).differentiableAt.hasDerivAt
  have hJ' := (originalJ_analytic s hs).deriv.differentiableAt.hasDerivAt
  have hH' := (actualHatPeriod_analytic s hs).deriv.differentiableAt.hasDerivAt
  have hh := (hJ.mul hH').sub (hJ'.mul hH)
  convert hh using 1
  · rfl
  · linear_combination (originalJ_picard_fuchs hs) * actualHatPeriod s -
      (actualHatPeriod_picard_fuchs hs) * positiveNote9Period s

lemma originalHatWronskian_constant {s t : ℂ}
    (hs : s ∈ note9FullDomain) (ht : t ∈ note9FullDomain) :
    originalHatWronskian s = originalHatWronskian t := by
  exact note9FullDomain_open.is_const_of_deriv_eq_zero note9FullDomain_convex.isPreconnected
    (fun q hq => (originalHatWronskian_hasDerivAt hq).differentiableAt.differentiableWithinAt)
    (fun q hq => (originalHatWronskian_hasDerivAt hq).deriv) hs ht

/-- The normalization is calibrated on the two actual contour representatives. -/
theorem originalHatWronskian_value {s : ℂ} (hs : s ∈ note9FullDomain) :
    originalHatWronskian s = -24 * Real.pi * I / 5 := by
  let q : ℂ := I / 20000
  have hq : q ∈ hatSmallDomain := by norm_num [q, hatSmallDomain, norm_div]
  have hqL : q ∈ lowerContourDomain :=
    ⟨hq.1, by linarith [hq.2]⟩
  have hJE : positiveNote9Period =ᶠ[𝓝 q] nativeLowerContourPeriod := by
    filter_upwards [lowerContourDomain_open.mem_nhds hqL] with t ht
    rw [positiveNote9Period_eq]
    exact nativeNote9CWPeriod_eq ht
  have hHE : actualHatPeriod =ᶠ[𝓝 q] nativeSmallCirclePeriod := by
    filter_upwards [hatSmallDomain_open.mem_nhds hq] with t ht
    exact actualHatPeriod_eq_smallCircle ht
  rw [originalHatWronskian_constant hs (hatSmall_subset_full hq)]
  change positiveNote9Period q * deriv actualHatPeriod q -
    deriv positiveNote9Period q * actualHatPeriod q = _
  rw [hJE.eq_of_nhds, hHE.eq_of_nhds, hJE.deriv_eq, hHE.deriv_eq]
  exact actualPeriodWronskian_value hqL

theorem originalHatJetMatrix_det {s : ℂ} (hs : s ∈ note9FullDomain) :
    (originalHatJetMatrix s).det = -24 * Real.pi * I / 5 := by
  rw [originalHatJetMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  convert originalHatWronskian_value hs using 1
  unfold originalHatWronskian
  ring

theorem originalHatJetMatrix_det_isUnit {s : ℂ} (hs : s ∈ note9FullDomain) :
    IsUnit (originalHatJetMatrix s).det := by
  rw [originalHatJetMatrix_det hs]
  apply isUnit_iff_ne_zero.mpr
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (by norm_num)

theorem originalHatJetMatrix_isUnit {s : ℂ} (hs : s ∈ note9FullDomain) :
    IsUnit (originalHatJetMatrix s) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (originalHatJetMatrix_det_isUnit hs)

theorem originalHatJetMatrix_inverse_left {s : ℂ} (hs : s ∈ note9FullDomain) :
    (originalHatJetMatrix s)⁻¹ * originalHatJetMatrix s = 1 :=
  Matrix.nonsing_inv_mul _ (originalHatJetMatrix_det_isUnit hs)

theorem originalHatJetMatrix_inverse_right {s : ℂ} (hs : s ∈ note9FullDomain) :
    originalHatJetMatrix s * (originalHatJetMatrix s)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (originalHatJetMatrix_det_isUnit hs)

theorem originalHatJetMatrix_mulVec_injective {s : ℂ} (hs : s ∈ note9FullDomain) :
    Function.Injective (originalHatJetMatrix s).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (originalHatJetMatrix_isUnit hs)

theorem originalHat_joint_jet_nonzero {s : ℂ} (hs : s ∈ note9FullDomain) :
    positiveNote9Period s ≠ 0 ∨ deriv positiveNote9Period s ≠ 0 := by
  by_contra! he
  have hh := originalHatWronskian_value hs
  simp only [originalHatWronskian, he.1, he.2, zero_mul, sub_zero] at hh
  have hn : (-24 * (Real.pi : ℂ) * I / 5) ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (by norm_num)
  exact hn hh.symm

end WP.Analysis.PainleveActualHat
