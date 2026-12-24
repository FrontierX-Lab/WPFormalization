import Papers.WP.Proof.HigherOrder.V5KernelMomentMetadata
import Papers.WP.Proof.HigherOrder.V5KernelShiftMetadata

set_option autoImplicit false
noncomputable section
namespace WP.HigherOrder.V5
open Set WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining

lemma actual_bounded_component_gamma_order (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax : ℝ)
    (hk : PolynomialKernelControl P Ω ρ C0 Amax) (hC : 1 ≤ C0)
    (g s r : ℕ) (d : List ℕ) (hr : r = 2*g+s) (hr1 : 1 ≤ r)
    (hlen : d.length = s+1 ∨ d.length = s+2) (hs : Stable g d.length)
    (z : ℂ) (hz : z ∈ Ω) :
    ‖Analysis.complexSmallW P kernelReferenceRoot g d z‖ ≤ C0^r*Real.Gamma (r : ℝ) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hsmall⟩ := hk
  have hc0 : 0 ≤ C0 := zero_le_one.trans hC
  have hdim : 1 ≤ complexity g d.length := by unfold Stable at hs; unfold complexity; omega
  rcases hlen with hlen | hlen
  · have he : complexity g d.length = r-1 := by unfold complexity; omega
    have hr2 : 2 ≤ r := by omega
    have hn := hsmall g d hs z hz
    rw [he] at hn
    exact hn.trans (mul_le_mul (pow_le_pow_right₀ hC (by omega)) (Gamma_nat_sub_one_le r hr2)
      (Real.Gamma_nonneg_of_nonneg (Nat.cast_nonneg _)) (pow_nonneg hc0 _))
  · have he : complexity g d.length = r := by unfold complexity; omega
    simpa only [he] using hsmall g d hs z hz

lemma actual_bounded_component_label_metadata (P : PsiTheory) (Ω : Set ℂ) (ρ C0 Amax : ℝ)
    (hk : PolynomialKernelControl P Ω ρ C0 Amax) (hC : 1 ≤ C0)
    (M p j g s r : ℕ) (hM : 2 ≤ M) (d : List ℕ) (hp : 1 ≤ p) (hr : r = 2*g+s)
    (hr1 : 1 ≤ r) (hrj : r ≤ j) (hlen : d.length = s+1 ∨ d.length = s+2)
    (hs : Stable g d.length) (z : ℂ) (hz : z ∈ Ω) :
    (Nat.choose (p-1) s : ℝ)*‖Analysis.complexSmallW P kernelReferenceRoot g d z‖ ≤
      C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ∧
    C0^r*(p : ℝ)^s*Real.Gamma (r : ℝ)/(s.factorial : ℝ) ≤ C0^r*((p+r : ℕ) : ℝ)^r ∧
    C0^r*((p+r : ℕ) : ℝ)^r ≤ C0^r*scalarOrderWeight (M : ℝ) j p^r := by
  have hc0 : 0 ≤ C0 := zero_le_one.trans hC
  have hnorm := actual_bounded_component_gamma_order P Ω ρ C0 Amax hk hC g s r d hr hr1 hlen hs z hz
  have hchoose : (Nat.choose (p-1) s : ℝ) ≤ (p : ℝ)^s/(s.factorial : ℝ) :=
    (Nat.choose_le_pow_div s (p-1)).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (show p-1 ≤ p by omega)) _)
      (Nat.cast_nonneg _))
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ ((p : ℝ)^s/(s.factorial : ℝ))*(C0^r*Real.Gamma (r : ℝ)) :=
        mul_le_mul hchoose hnorm (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · have hb := mul_le_mul_of_nonneg_left (scalar_gamma_factorial_count p r s hr1 (by omega))
      (pow_nonneg hc0 r)
    convert hb using 1
    ring
  · have hMr : (r : ℝ) ≤ (M : ℝ)*j := by
      have hrjR : (r : ℝ) ≤ j := by exact_mod_cast hrj
      have hMR : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
      have hm := mul_le_mul_of_nonneg_right hMR (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      linarith
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hc0 r)
    apply pow_le_pow_left₀ (Nat.cast_nonneg _) _ r
    simp only [scalarOrderWeight,Nat.cast_add]
    linarith

end WP.HigherOrder.V5
