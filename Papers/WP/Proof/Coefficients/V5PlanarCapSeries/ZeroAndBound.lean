import Papers.WP.Proof.Coefficients.V5PlanarCapSeries.AnalyticUniform

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume.PlanarCap
open Set Filter WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open scoped Topology

lemma planar_phi_first_low_coefficients (P : PsiTheory) :
    realCoeff (iteratedDeriv 1 (Phi P 0)) 0=0 ∧ realCoeff (iteratedDeriv 1 (Phi P 0)) 1=0 := by
  constructor
  · have h := general_planar_type_coefficient P 0
    rw [general_planar_type_weight_zero] at h
    linarith
  · have h := general_planar_type_coefficient P 1
    rw [general_planar_type_weight_one] at h
    linarith

lemma planar_phi_first_cap_coefficient (P : PsiTheory) (j : ℕ) :
    realCoeff (iteratedDeriv 1 (Phi P 0)) (j+2)=primitivePlanarWeight P (j+2) := by
  have h := general_planar_type_coefficient P (j+2)
  simp only [generalPlanarTypeWeight,ite_eq_left (by omega : 2≤j+2),one_pow,mul_one] at h
  linarith

lemma planar_phi_first_cap_hasSum (P : PsiTheory) (x : ℝ) (hx : x∈Ico (0:ℝ) xCritical) :
    HasSum (fun j : ℕ => primitivePlanarWeight P (j+2)*x^(j+2)) (markedF P 0 1 x) := by
  have hh := (hasSum_nat_add_iff' 2).mpr (general_planar_phi_first_hasSum P x hx)
  obtain ⟨h0,h1⟩ := planar_phi_first_low_coefficients P
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,h0,h1,zero_mul,add_zero,zero_add,sub_zero,
    planar_phi_first_cap_coefficient] using hh

lemma cap_real_hasSum (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (L x : ℝ) (hL : 0≤L) (hx : x∈Ico (0:ℝ) xCritical) :
    HasSum (fun j : ℕ => capCoefficient P G L j*x^(j+2)) (planarCapSeries P G L x).re := by
  have hz : ‖(x:ℂ)‖≤xCritical := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1];exact hx.2.le
  have ht (j : ℕ) : (capTerm P G L j (x:ℂ)).re=capCoefficient P G L j*x^(j+2) := by
    unfold capTerm
    rw [←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re]
  have hh := ((cap_summable P G L hL (x:ℂ) hz).hasSum).mapL Complex.reCLM
  simpa only [Complex.reCLM_apply,ht,←planarCapSeries_eq_tsum] using hh

lemma cap_zero_identification (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (x : ℝ) (hx : x∈Ico (0:ℝ) xCritical) :
    planarCapSeries P G 0 x=iteratedDeriv 1 (Phi P 0) x := by
  have hs := (planar_phi_first_cap_hasSum P x hx).mapL Complex.ofRealCLM
  have ht (j : ℕ) : Complex.ofRealCLM (primitivePlanarWeight P (j+2)*x^(j+2))=capTerm P G 0 j x := by
    rw [capTerm,cap_coefficient_zero]
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow]
  have he : planarCapSeries P G 0 x=(markedF P 0 1 x:ℂ) := by
    rw [planarCapSeries_eq_tsum]
    convert hs.tsum_eq using 1
    · apply tsum_congr
      intro j
      exact (ht j).symm
    · rfl
  rw [he]
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    exact (PositiveConvolution.Phi_iteratedDeriv_real P 0 1 x (by rw [abs_of_nonneg hx.1];exact hx.2)).symm

theorem planar_cap_series_properties_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (L : ℝ) (hL : 0≤L) :
    AnalyticOnNhd ℂ (planarCapSeries P G L) (Metric.ball 0 xCritical) ∧
    (∀ x∈Ico (0:ℝ) xCritical,
      planarCapSeries P G 0 x=iteratedDeriv 1 (Phi P 0) x ∧
      (planarCapSeries P G L x).re≤Real.exp (L/2)*(iteratedDeriv 1 (Phi P 0) x).re) := by
  refine ⟨cap_analytic P G L hL,?_⟩
  intro x hx
  refine ⟨cap_zero_identification P G x hx,?_⟩
  have hcap := cap_real_hasSum P G L x hL hx
  have hmajor := (planar_phi_first_cap_hasSum P x hx).mul_left (Real.exp (L/2))
  change (planarCapSeries P G L x).re≤Real.exp (L/2)*markedF P 0 1 x
  rw [←hcap.tsum_eq,←hmajor.tsum_eq]
  exact hcap.summable.tsum_le_tsum (fun j =>
    by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (cap_coefficient_upper P G L hL j) (pow_nonneg hx.1 (j+2))) hmajor.summable

end WP.V5.CoefficientsVolume.PlanarCap
