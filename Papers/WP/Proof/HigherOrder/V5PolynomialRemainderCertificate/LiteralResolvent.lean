import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.LinearResolvent

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.V5.PolynomialCertificate.Completion WP.V5.Task2.HigherOrder.Remaining PowerSeries

lemma literal_scalar_resolvent (Cex C B b δ A0 : ℝ) (hCex : 1≤Cex) (hC : 0<C) (hB : 0<B)
    (hb : 0<b) (hδ : 0<δ) (hA : 0<A0) :
    SeriesAnalyticNearZero (scalarErrorMajorant (knownAndExactMajorant Cex C B) b δ A0) ∧
      ∃ Crem Brem : ℝ,0<Crem ∧ 0<Brem ∧ ∀ L,
        0≤PowerSeries.coeff L (scalarErrorMajorant (knownAndExactMajorant Cex C B) b δ A0) ∧
        PowerSeries.coeff L (scalarErrorMajorant (knownAndExactMajorant Cex C B) b δ A0)≤Crem*Brem^L := by
  let V := knownAndExactMajorant Cex C B
  obtain ⟨r,hr,hF,hE,hH,hG⟩ := known_error_components_convergent Cex C B b δ hCex hC hB hb hδ
  have hV := knownAndExact_positive Cex C B (by linarith) hC.le hB.le
  have hFp := errorForcing_positive V b δ hV hb.le hδ
  have hEp := errorKernelE_positive V b hV hb.le
  have hHp := errorKernelH_positive V b hV hb.le
  have hGp := errorKernelG_positive V b hV hb.le
  have hKp := psPositive_add (psPositive_add hEp hHp) hGp
  have hKs := scalarSummable_add (scalarSummable_add hE hH) hG
  have hK0 := errorKernel_constants V b
  have hz : constantCoeff (PowerSeries.C A0*(errorKernelE V b+errorKernelH V b+errorKernelG V b))=0 := by
    simp only [map_mul,PowerSeries.constantCoeff_C,map_add,hK0.1,hK0.2.1,hK0.2.2,add_zero,mul_zero]
  have hh := scalar_linear_resolvent_analytic (PowerSeries.C A0*errorForcing V b δ)
    (PowerSeries.C A0*(errorKernelE V b+errorKernelH V b+errorKernelG V b))
    (psPositive_mul (psPositive_C A0 hA.le) hFp) (psPositive_mul (psPositive_C A0 hA.le) hKp) hz r hr
    (scalarSummable_mul (scalarSummable_C A0 r) hF (psPositive_C A0 hA.le) hFp hr.le)
    (scalarSummable_mul (scalarSummable_C A0 r) hKs (psPositive_C A0 hA.le) hKp hr.le)
  exact hh

end WP.V5.PolynomialRemainder
