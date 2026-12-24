import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.OriginalOrbitalGridBudget
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.OriginalMomentPolynomialRemainder
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.ReciprocalMomentCoefficientBound
import Papers.WP.Proof.Spectral.Huang.CoefficientSource.NormProof.MomentCoefficientCuspGrowth
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualSupplierTargets

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Spectral.CoefficientComposite
open WP.External WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open CriticalCountProof SharpFirstMoment Finset Polynomial Real

/-- The coefficient norm follows from the original same-source expansion and
the degree-in-cusp part of Theorem 3.11. No detector transfer estimate or
prior coefficient-norm theorem appears in the proof. -/
theorem actual_source_coefficient_norm_on_polynomial_orders {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (Bsrc : SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (orders : ℕ → Prop)
    (hexp : ActualSupplierTargets.actual_source_expansion_target G H A Bsrc Wsrc Dsrc)
    (hpoly : ∀ i : ℕ, 2 ≤ i → orders i → ∀ f : HuangTestSpace, ∃ q : Polynomial ℝ,
      q.natDegree ≤ i ∧ ∀ n : ℕ, q.eval (n : ℝ) = huangCanonicalCoefficients G H A (i-1) n f)
    (b : HuangBump) :
    ∃ C₀ D₀ : ℕ, 1 ≤ C₀ ∧ 1 ≤ D₀ ∧
      ∀ (i Q n : ℕ) (p : Polynomial ℝ), 2 ≤ i → orders i → 1 ≤ Q → 1 ≤ n →
        (Polynomial.X*p).natDegree ≤ Q →
        |huangCanonicalCoefficients G H A (i-1) n (huangPolynomialTest b (Polynomial.X*p))| ≤
          (n+1 : ℝ)^i * (((C₀*(Q+i) : ℕ) : ℝ)^(D₀*i)) * huangPolynomialNorm b p := by
  obtain ⟨C, hC, hExp⟩ := hexp
  obtain ⟨L, B, hL, hB, ha, ht⟩ := actual_bump_tests b
  obtain ⟨c, hc, hcC, hcK, hBc, hEc⟩ := exists_moment_constant C (⌈L⌉₊ + 2) L B
  have hMoment := source_moments_of_expansion G H A b L B C c hC hL hB ht hExp hcC hcK hBc hEc
  obtain ⟨M, hM, hOrb⟩ := original_orbital_reciprocal_sample_budget G H A Bsrc Wsrc b L B hL hB ha ht
  obtain ⟨C₀, h₀⟩ := exists_nat_gt (max (32 * (c : ℝ)) (2 * (M + 1)))
  have hC₀ : 32 * c ≤ C₀ := by exact_mod_cast (le_max_left _ _).trans h₀.le
  have hScale : 2 * (M + 1) ≤ C₀ := (le_max_right _ _).trans h₀.le
  refine ⟨C₀, 2 * c + 8, by omega, by omega, ?_⟩
  intro i Q n p hi hoi hQ hn hdeg
  let N := huangPolynomialNorm b p
  let K := momentSampleGenus c Q i
  have hN : 0 ≤ N := (huangPolynomialBound_norm b p (zero_le_one.trans ha.le)).1
  have hTest := polynomial_test_admissible b L B (zero_le_one.trans hL) hB ht
    (Polynomial.X * p) Q hdeg
  let f : HuangTestSpace := ofHuangTest (huangPolynomialTest b (Polynomial.X * p)) _ _ hTest
  obtain ⟨F, hFi, hEval⟩ := hpoly i hi hoi f
  have hValues (r : ℕ) : F.eval (r : ℝ) = actualPolynomialMomentCoefficient G H A b p r i := by
    rw [hEval, actualPolynomialMomentCoefficient, shiftedMomentCoefficient, ite_eq_right (show i ≠ 1 by omega)]
    rfl
  have hGrid (r : ℕ) (hr : r ∈ Icc 1 (i + 1)) : |F.eval (r : ℝ)| ≤
      (2 * (K : ℝ) * (Q + i : ℝ) ^ 2) ^ i * (2 * ((M + 1) * N)) := by
    have hr₀ := (mem_Icc.mp hr).1
    have hr₁ := (mem_Icc.mp hr).2
    obtain ⟨_, _, hMesh, _⟩ := momentSampleGenus_budget c Q i r K hc hQ hi hr₁ le_rfl
    have hK : 0 < K := by
      change 8 * (Q + i) ^ 2 ≤ K at hMesh
      have hd : 1 ≤ (Q + i) ^ 2 := by
        simpa only [one_pow] using Nat.pow_le_pow_left (show 1 ≤ Q + i by omega) 2
      omega
    rw [hValues]
    have hExtract := individual_moment_from_integer_genus_samples
      (actualPolynomialMomentCoefficient G H A b p r)
      (fun g => huangOrbitalExpectation G H g r (huangPolynomialTest b (Polynomial.X * p)) ((Q : ℝ) * L) / (g : ℝ))
      (Q + i) i K (by omega) (by omega) hK hMesh M N (by linarith) hN
    rw [← Nat.cast_add]
    apply hExtract
    · intro g hg
      obtain ⟨hg₃, hgrow, _, hG⟩ := momentSampleGenus_budget c Q i r g hc hQ hi hr₁ hg
      have hg₀ : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
      let u : ℝ := (c * (Q + i + 1) * (r + 1) : ℕ)
      let v : ℝ := (c * 2 * (r + 1) : ℕ)
      have hVu : v ≤ u := by
        dsimp [v, u]
        exact_mod_cast (Nat.mul_le_mul_right (r + 1) (Nat.mul_le_mul_left c (show 2 ≤ Q + i + 1 by omega)))
      have hVg : v ^ c ≤ g := by
        apply (pow_le_pow_left₀ (by positivity) hVu _).trans
        exact (le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 7)).trans hG
      have hBaseRaw := hMoment g r 2 1 (by omega) (by omega) hVg
      have hRatio : v ^ (c * 2) / (g : ℝ) ^ 2 ≤ 1 := by
        apply (div_le_iff₀ (pow_pos hg₀ 2)).2
        rw [one_mul, pow_mul]
        exact pow_le_pow_left₀ (by positivity) hVg 2
      have hBase : |huangOrbitalExpectation G H g r (huangConvolutionTest b 1) L -
          huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ) := by
        have h' := hBaseRaw.trans hRatio
        norm_num [sourceMomentCoefficient, shiftedMomentCoefficient] at h'
        rw [← sub_div, abs_div, abs_of_pos hg₀] at h'
        linarith [(div_le_iff₀ hg₀).mp h']
      exact hOrb g r Q hg₃ hr₀ hQ hgrow hBase p hdeg
    · intro g hg
      exact actual_polynomial_moment_at_genus_sample G H A b p L B hL hB ha ht C c hC hc
        hcC hcK hBc hEc hExp Q i g r hQ hi hr₁ hdeg hg
  have hValue := hEval n
  change F.eval (n : ℝ) = huangCanonicalCoefficients G H A (i - 1) n
    (huangPolynomialTest b (Polynomial.X * p)) at hValue
  rw [← hValue]
  exact coefficient_cusp_growth_from_moment_nodes c C₀ Q i n hc hC₀ hQ hi M N (by linarith) hN
    hScale F hFi hGrid

end WP.V5.Spectral.CoefficientComposite
