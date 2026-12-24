import Papers.WP.Proof.Spectral.Huang.Polynomial.OrbitalLinear
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialObjects
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.LinearAlgebra.Span.Basic

noncomputable section
universe u v w
namespace WP.V5.Spectral.CriticalCountProof
open WP.External Real Finset Polynomial

def polynomialTestLinear (b : HuangBump) : Polynomial ℝ →ₗ[ℝ] (ℝ → ℝ) :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton ℝ (ℝ → ℝ) (huangConvolutionTest b j)

lemma polynomialTestLinear_apply (b : HuangBump) (p : Polynomial ℝ) :
    polynomialTestLinear b p = huangPolynomialTest b p := by
  funext x
  simp only [polynomialTestLinear,Polynomial.lsum_apply,Polynomial.sum_def,
    LinearMap.toSpanSingleton_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,huangPolynomialTest]

lemma polynomialTest_X_pow (b : HuangBump) (j : ℕ) :
    huangPolynomialTest b (Polynomial.X^j) = huangConvolutionTest b j := by
  rw [←polynomialTestLinear_apply]
  simp [polynomialTestLinear,Polynomial.lsum,Polynomial.X_pow_eq_monomial,
    Polynomial.sum_monomial_index]

lemma polynomial_test_admissible (b : HuangBump) (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (p : Polynomial ℝ) (Q : ℕ) (hdeg : p.natDegree ≤ Q) :
    HuangTest (huangPolynomialTest b p) ((Q:ℝ)*L) ((∑j∈p.support,|p.coeff j|)*B) := by
  have hT : 0 ≤ (Q:ℝ)*L := mul_nonneg (Nat.cast_nonneg _) hL
  have hj (j : ℕ) (hjs : j ∈ p.support) :
      HuangTest (p.coeff j • huangConvolutionTest b j) ((Q:ℝ)*L) (|p.coeff j| * B) := by
    have hjQ : j ≤ Q := (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hjs)).trans hdeg
    have hc : HuangTest (huangConvolutionTest b j) ((Q:ℝ)*L) B := by
      by_cases hz : j=0
      · subst j
        change HuangTest (0 : ℝ → ℝ) ((Q:ℝ)*L) B
        exact huangTest_bound_mono (huangTest_mono huangTest_zero hT) hB
      · exact huangTest_mono (ht j (by omega))
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hjQ) hL)
    exact huangTest_smul (p.coeff j) hc
  have hs := huangTest_finset_sum p.support (fun j => p.coeff j • huangConvolutionTest b j)
    (fun j => |p.coeff j| * B) ((Q:ℝ)*L) hT hj
  have he : (∑j∈p.support,p.coeff j • huangConvolutionTest b j) = huangPolynomialTest b p := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,huangPolynomialTest]
  rw [he,←sum_mul] at hs
  exact hs

def convolutionTestInSpace (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (j : ℕ) : HuangTestSpace :=
  ⟨huangConvolutionTest b j,by
    by_cases hz : j=0
    · subst j
      exact ⟨0,0,by change HuangTest (0 : ℝ → ℝ) 0 0; exact huangTest_zero⟩
    · exact ⟨(j:ℝ)*L,B,ht j (by omega)⟩⟩

def polynomialTestInSpace (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) :
    Polynomial ℝ →ₗ[ℝ] HuangTestSpace :=
  Polynomial.lsum fun j => LinearMap.toSpanSingleton ℝ HuangTestSpace (convolutionTestInSpace b L B ht j)

lemma polynomialTestInSpace_coe (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (p : Polynomial ℝ) : (polynomialTestInSpace b L B ht p : ℝ → ℝ) = huangPolynomialTest b p := by
  funext x
  simp only [polynomialTestInSpace,Polynomial.lsum_apply,Polynomial.sum_def,
    LinearMap.toSpanSingleton_apply,Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,convolutionTestInSpace,huangPolynomialTest]

/-- One genuine actual orbital functional, independent of the later degree Q. -/
def polynomialOrbitalLinear {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (g n : ℕ) (hg : 3 ≤ g) (b : HuangBump) (L B : ℝ)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B) :
    Polynomial ℝ →ₗ[ℝ] ℝ :=
  (actualOrbitalLinear G H A g n hg).comp (polynomialTestInSpace b L B ht)

theorem polynomialOrbitalLinear_common_cutoff {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (g n : ℕ) (hg : 3 ≤ g) (b : HuangBump)
    (L B : ℝ) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (ht : ∀ j : ℕ,1 ≤ j → HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) B)
    (p : Polynomial ℝ) (Q : ℕ) (hdeg : p.natDegree ≤ Q) :
    polynomialOrbitalLinear G H A g n hg b L B ht p =
      huangOrbitalExpectation G H g n (huangPolynomialTest b p) ((Q:ℝ)*L) := by
  change actualOrbitalLinear G H A g n hg (polynomialTestInSpace b L B ht p)=_
  have hc := polynomialTestInSpace_coe b L B ht p
  have hp := polynomial_test_admissible b L B hL hB ht p Q hdeg
  have hh := actualOrbitalLinear_apply G H A g n hg (polynomialTestInSpace b L B ht p)
    ((Q:ℝ)*L) ((∑j∈p.support,|p.coeff j|)*B) (by rwa [hc])
  simpa only [hc] using hh

end WP.V5.Spectral.CriticalCountProof
