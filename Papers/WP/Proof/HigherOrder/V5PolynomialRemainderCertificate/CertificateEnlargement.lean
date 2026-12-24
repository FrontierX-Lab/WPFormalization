import Papers.WP.Proof.HigherOrder.V5PolynomialRemainderCertificate.ActualSuprema

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.PolynomialRemainder
open WP.V5.Task2.HigherOrder.Remaining

lemma coefficient_certificate_positive (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B : ℝ)
    (M : ℕ) (a star : FourSeries) (h : PolynomialCoefficientCertificate P Ω ρ C0 Amax b1 b3 C B M a star) :
    0<C ∧ 0<B := by
  obtain ⟨_hk,_hM,_hgap,_hsum,_hC1,_hmom,_hb1,_hb3,hC,hB,_rest⟩ := h
  exact ⟨hC,hB⟩

lemma coefficient_certificate_enlarge (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax b1 b3 C B C' B' : ℝ)
    (M : ℕ) (a star : FourSeries) (hC : C≤C') (hB : B≤B')
    (h : PolynomialCoefficientCertificate P Ω ρ C0 Amax b1 b3 C B M a star) :
    PolynomialCoefficientCertificate P Ω ρ C0 Amax b1 b3 C' B' M a star := by
  obtain ⟨hk,hM,hgap,hsum,hC1,hmom,hb1,hb3,hCp,hBp,ha,hconst,hfour,hsys,hunique,hanalytic,hbounds,hHG,hpa,hga⟩ := h
  refine ⟨hk,hM,hgap,hsum,hC1,hmom,hb1,hb3,hCp.trans_le hC,hBp.trans_le hB,ha,hconst,hfour,hsys,hunique,hanalytic,?_,hHG,hpa,hga⟩
  intro row j
  refine ⟨(hbounds row j).1,(hbounds row j).2.1,?_⟩
  exact (hbounds row j).2.2.trans (mul_le_mul hC (pow_le_pow_left₀ hBp.le hB j)
    (pow_nonneg hBp.le j) (hCp.le.trans hC))

end WP.V5.PolynomialRemainder
