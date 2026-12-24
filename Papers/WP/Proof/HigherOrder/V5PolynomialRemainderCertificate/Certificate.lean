import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ExactFactors
import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ActualRows
import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.LiteralResolvent
import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.CertificateEnlargement

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open Set WP.HigherOrder WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining
open WP.V5.PolynomialCertificate WP.V5.PolynomialCertificate.Completion

theorem polynomial_remainder_four_majorants_proof (P : PsiTheory) :
    ∃ (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B0 : ℝ) (M : ℕ)
      (coeff star err : FourSeries) (Cex b δ0 A0 Crem Brem : ℝ),
      PolynomialCoefficientCertificate P Ω ρ C0 Amax b1 b3 C B0 M coeff star ∧
      0 < b ∧ 0 < δ0 ∧ δ0 ≤ 1 ∧ B0*δ0 < 1/2 ∧ 0 < A0 ∧
      0 < Crem ∧ 0 < Brem ∧ ExactFactorControl P M δ0 Cex ∧
      RepresentsRemainderSup P M err ∧
      (∀ row, PowerSeries.constantCoeff (err row) = 0) ∧
      let V := knownAndExactMajorant Cex C B0
      let Rstar := scalarErrorMajorant V b δ0 A0
      RemainderFourInequalities err V b δ0 ∧
      PowerSeries.constantCoeff (errorKernelE V b) = 0 ∧
      PowerSeries.constantCoeff (errorKernelH V b) = 0 ∧
      PowerSeries.constantCoeff (errorKernelG V b) = 0 ∧
      seriesLE (totalErrorSeries err)
        (PowerSeries.C A0*errorForcing V b δ0+
          PowerSeries.C A0*(errorKernelE V b+errorKernelH V b+errorKernelG V b)*totalErrorSeries err) ∧
      SeriesAnalyticNearZero Rstar ∧
      (∀ L, 0 ≤ PowerSeries.coeff L Rstar ∧
        PowerSeries.coeff L (totalErrorSeries err) ≤ PowerSeries.coeff L Rstar ∧
        PowerSeries.coeff L Rstar ≤ Crem*Brem^L) := by
  obtain ⟨D,Q,N,hD,hQ,_hN,hraw⟩ := actual_raw_remainder_sup_bound P
  obtain ⟨C0,Amax,hk,hall⟩ := actual_polynomial_certificates_every_admissible_scale P
  obtain ⟨M,hM,hlower,hgap⟩ := moment_scale_exists kernelReferenceRadius (N : ℝ) hk.2.2.2.2.1
  have hNM : N≤M := by exact_mod_cast hlower
  obtain ⟨Cc,Bc,coeff,star,hcert⟩ := hall M hM hgap
  have hpos := coefficient_certificate_positive P _ _ C0 Amax _ _ Cc Bc M coeff star hcert
  have hCc := hpos.1
  have hBc := hpos.2
  let C := Cc+D
  let B0 := Bc+Q
  have hC : 0<C := by dsimp [C]; positivity
  have hB0 : 0<B0 := by dsimp [B0]; positivity
  have hcert' := coefficient_certificate_enlarge P _ _ C0 Amax _ _ Cc Bc C B0 M coeff star
    (by dsimp [C]; linarith) (by dsimp [B0]; linarith) hcert
  obtain ⟨δ,Cex,hδ,_hδ1,hfactors⟩ := actual_exact_factor_control P
  let δ0 := min δ (min 1 ((4*(B0+1))⁻¹))
  have hδ0 : 0<δ0 := lt_min hδ (lt_min zero_lt_one (inv_pos.mpr (by positivity)))
  have hδ0δ : δ0≤δ := min_le_left _ _
  have hδ01 : δ0≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδden : δ0≤(4*(B0+1))⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have hBδ : B0*δ0<1/2 := by
    have hh := mul_le_mul_of_nonneg_left hδden (show 0≤4*(B0+1) by positivity)
    rw [mul_inv_cancel₀ (by positivity)] at hh
    nlinarith
  have hBδinv : B0≤δ0⁻¹ := by
    have hh : B0≤1/δ0 := (le_div_iff₀ hδ0).2 (by linarith)
    simpa only [one_div] using hh
  have hQδinv : Q≤δ0⁻¹ := (by dsimp [B0]; linarith : Q≤B0).trans hBδinv
  let b := C+1
  have hb : 0<b := by dsimp [b]; positivity
  have hDb : D≤b := by dsimp [b,C]; linarith [hpos.1]
  let err := actualErrorSeries P M
  obtain ⟨herr,herr0,herrors⟩ := actual_error_representatives_with_bound P M D Q hD.le hQ.le (hraw M hNM)
  have herrp : ∀ row,psPositive (err row) := fun row L => (herrors row L).1
  let V := knownAndExactMajorant Cex C B0
  have hExact : ExactFactorControl P M δ0 Cex := exact_factor_control_smaller P M δ0 δ Cex hδ0δ (hfactors M hM)
  have hV : psPositive V := knownAndExact_positive Cex C B0 (by linarith [hExact.1]) hC.le hB0.le
  have hforce : ∀ row,seriesLE (err row) (errorForcing V b δ0) := by
    intro row L
    have hh := mul_le_mul hDb (pow_le_pow_left₀ hQ.le hQδinv L) (pow_nonneg hQ.le L) hb.le
    exact (herrors row L).2.trans (hh.trans (forcing_geometric_lower V b δ0 hV hb.le hδ0 L))
  have hrows := error_rows_of_forcing err V b δ0 herrp hV hb.le hforce
  have hlinear := total_error_linear_of_forcing err V b δ0 herrp hV hb.le hforce
  have hzeros := errorKernel_constants V b
  obtain ⟨hanalytic,Crem,Brem,hCrem,hBrem,hR⟩ := literal_scalar_resolvent Cex C B0 b δ0 4 hExact.1 hC hB0 hb hδ0 (by norm_num)
  have hKp := psPositive_mul (psPositive_C 4 (by norm_num))
    (psPositive_add (psPositive_add (errorKernelE_positive V b hV hb.le) (errorKernelH_positive V b hV hb.le))
      (errorKernelG_positive V b hV hb.le))
  have hK0 : PowerSeries.constantCoeff (PowerSeries.C 4*(errorKernelE V b+errorKernelH V b+errorKernelG V b))=0 := by
    simp only [map_mul,PowerSeries.constantCoeff_C,map_add,hzeros.1,hzeros.2.1,hzeros.2.2,add_zero,mul_zero]
  have hdom := positive_resolvent_dominates (PowerSeries.C 4*errorForcing V b δ0)
    (PowerSeries.C 4*(errorKernelE V b+errorKernelH V b+errorKernelG V b)) (totalErrorSeries err) hKp hK0 hlinear
  refine ⟨kernelReferenceDomain,kernelReferenceRadius,C0,Amax,_,_,C,B0,M,coeff,star,err,Cex,b,δ0,4,Crem,Brem,
    hcert',hb,hδ0,hδ01,hBδ,by norm_num,hCrem,hBrem,hExact,herr,herr0,hrows,hzeros.1,hzeros.2.1,hzeros.2.2,
    hlinear,hanalytic,?_⟩
  intro L
  exact ⟨(hR L).1,hdom L,(hR L).2⟩

end WP.V5.PolynomialRemainder
