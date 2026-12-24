import Papers.WP.Proof.Spectral.Huang.Mean.WeightedExtension.ChebyshevLinear
import Papers.WP.Proof.Spectral.Huang.Mean.SmoothPolynomialCertificate.Errors

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.WeightedExtension
open Set Polynomial WP.V5.Task2.CriticalMoving
open scoped Topology

lemma uniform_approximation_rate (a : ℝ) (ha : 0<a) (r : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ f : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f →
      ∀ Q : ℕ, 1≤Q → ∀ x∈Icc 0 a,
        |(shiftedChebyshevTruncation a f Q).eval x-f x| ≤
          (C*compactDerivativeNorm a (r+4) f)/(Q:ℝ)^(r+2) := by
  obtain ⟨C,hC,h⟩ := Chebyshev.Classical.smooth_chebyshev_approximation a ha (r+2) 0
  refine ⟨C,hC,?_⟩
  intro f hf Q hQ x hx
  have hb := h f hf Q hQ
  have hs := SmoothCertificate.abs_le_zero_norm a
    (fun x => (shiftedChebyshevTruncation a f Q).eval x-f x)
    (SmoothCertificate.difference_smooth a f hf Q) x hx
  refine hs.trans ?_
  have hR : r+2+2*0+2=r+4 := by omega
  rw [hR] at hb
  simpa only [zpow_neg,zpow_natCast,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm] using hb

lemma derivativeNorm_le_jet (a : ℝ) (ha : 0≤a) (m : ℕ) (f : ℝ → ℝ) (Z : ℝ)
    (h : CriticalMeanProof.JetBound m a f Z) : compactDerivativeNorm a m f ≤ Z := by
  apply csSup_le
  · refine ⟨|f 0|,0,Nat.zero_le _,0,⟨le_rfl,ha⟩,?_⟩
    simp
  · rintro z ⟨j,hj,x,hx,rfl⟩
    exact h.2 j hj x hx

end WP.V5.Spectral.WeightedExtension
