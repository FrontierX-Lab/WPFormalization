import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualOrbital
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpActualFirstMoment
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

universe u v w

namespace WP.V5.Spectral.NormalSourceMean
open WP WP.External Real MeasureTheory Polynomial
open WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.DetectorProof

/-- Lemma S.7 at the linear genus threshold, including the base orbital
error, the sharp nonnegative trace bound, and polynomial trace integrability. -/
theorem sublinear_sharp_first_moment {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry.{u,v,w} G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : WP.V5.Local.WPSource.ClassicalWPSource Bsrc)
    (Dsrc : WP.V5.Local.BorderedSource.ClassicalBorderedWPSource Wsrc A.bordered)
    (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ C I bf : ℝ, ∃ n₀ : ℕ, 1 ≤ C ∧ 0 ≤ I ∧ 0 ≤ bf ∧ 2 ≤ n₀ ∧
      ∀ (g n : ℕ), n₀ ≤ n → C * (n + 1 : ℝ) ≤ (g : ℝ) →
        ∃ hg : 3 ≤ g,
          |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
            huangLeadingOrbital (huangConvolutionTest b 1)| ≤
              C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ∧
          C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ (g : ℝ) ∧
          ∀ Q : ℕ, 1 ≤ Q →
            (∫ X, actualTrace A Bsrc Wsrc g n (by unfold Stable; omega) X b Q 1 d.length
              ∂wpProbability G g n) ≤
                SharpFirstMoment.firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) ∧
            ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
              Integrable (fun X => actualTrace A Bsrc Wsrc g n (by unfold Stable; omega) X b Q p d.length)
                (wpProbability G g n) := by
  obtain ⟨K, n₀, _hK, hn₀, horb⟩ := sublinear_actual_orbital_remainder G H A Bsrc Wsrc Dsrc
  obtain ⟨I, _, _, hI, _, _, hscalar⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  obtain ⟨bf, hbf, hpar⟩ := SharpFirstMoment.base_parabolic_linear b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  let ρ := huangOrder 0 d.length
  let F : ℝ := ((K * ρ : ℕ) : ℝ) ^ (K * ρ) * exp (3 * d.length) * d.bound
  let C := max 3 (max F (((K * ρ : ℕ) : ℝ) ^ K))
  have hC : 3 ≤ C := le_max_left _ _
  have hFC : F ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hKC : ((K * ρ : ℕ) : ℝ) ^ K ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, I, bf, n₀, by linarith, hI, hbf, hn₀, ?_⟩
  intro g n hn hdom
  have hs : 1 ≤ (n + 1 : ℝ) := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hgen : (n + 1 : ℝ) ≤ (g : ℝ) := by
    exact (show (n + 1 : ℝ) ≤ C * (n + 1 : ℝ) by
      nlinarith [mul_nonneg (show 0 ≤ C - 1 by linarith) (show 0 ≤ (n + 1 : ℝ) by positivity)]).trans hdom
  have hng : n ≤ g := by exact_mod_cast (show (n : ℝ) ≤ g by linarith)
  have hg : 3 ≤ g := by
    exact_mod_cast (show (3 : ℝ) ≤ g by
      nlinarith [mul_nonneg (show 0 ≤ C by linarith) (sub_nonneg.mpr hs)])
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hdom' := (mul_le_mul_of_nonneg_right hKC (by positivity : 0 ≤ (n + 1 : ℝ))).trans hdom
  have hf := d.convolution_tests 1 le_rfl
  simp only [Nat.cast_one, one_mul] at hf
  have hh := horb g n 0 (huangConvolutionTest b 1) d.length d.bound hf hn hdom'
  simp only [huangOrbitalRemainder, Finset.Icc_eq_empty (by decide : ¬1 ≤ (0 : ℕ)),
    Finset.sum_empty, sub_zero, Nat.zero_add, pow_one] at hh
  have hbase : |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ C * (n + 1 : ℝ) ^ 2 / (g : ℝ) := by
    calc
      _ ≤ _ := hh
      _ = F * ((n + 1 : ℝ) ^ 2 / (g : ℝ)) := by dsimp [F, ρ]; ring
      _ ≤ _ := by rw [mul_div_assoc]; gcongr
  have hscale : C * (n + 1 : ℝ) ^ 2 / (g : ℝ) ≤ (g : ℝ) := by
    apply (div_le_iff₀ hg0).mpr
    calc
      _ = (C * (n + 1 : ℝ)) * (n + 1 : ℝ) := by ring
      _ ≤ (g : ℝ) * (n + 1 : ℝ) := mul_le_mul_of_nonneg_right hdom (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hgen hg0.le
  refine ⟨hg, hbase, hscale, ?_⟩
  intro Q hQ
  have hnpos : 1 ≤ n := by omega
  let := SharpFirstMoment.positive_cusps_probability G g n (by unfold Stable; omega) hnpos
  have hdeg : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one, mul_one] using (hscalar Q 1 hQ hdeg).1
  have hmoment := SharpFirstMoment.sharp_first_moment G H A Bsrc Wsrc b d I bf hI hbf hid hpar
    g n Q hg hnpos hng hQ (hbase.trans hscale)
  refine ⟨hmoment.2, ?_⟩
  intro p hp
  exact (full_trace_integrable_expectation G H A Bsrc Wsrc b d g n Q hg hnpos hQ p hp).1

end WP.V5.Spectral.NormalSourceMean
