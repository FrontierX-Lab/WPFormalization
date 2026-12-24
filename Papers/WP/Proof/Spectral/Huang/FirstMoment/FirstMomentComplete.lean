import Papers.WP.Proof.Spectral.Huang.FirstMoment.AbsoluteOrbitalMoment
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.SharpFirstMoment
open WP.External WP.V5.Local.WPSource CriticalMeanProof DetectorProof
  MeasureTheory Polynomial Real

/-- Complete source(6.5)--(6.6), with constants fixed before ALL geometries,
genera/cusp counts/degrees/polynomials. The source lemma explicitly assumes
1≤n≤g, overriding the appendix's ambient n≥0 convention. -/
def FirstMomentTarget {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
    (b : HuangBump) (d : HuangPolynomialData G H A b) (I J bf : ℝ) : Prop :=
  0 ≤ I ∧ 0 ≤ J ∧ 0 ≤ bf ∧
  (∀ (Q : ℕ) (p : Polynomial ℝ), 1 ≤ Q → (Polynomial.X * p).natDegree ≤ Q →
    |identityTerm b p| ≤ I * realPolynomialNorm p ∧
    |parabolicTerm b p d.length Q| ≤ J * (Q : ℝ) ^ 2 * realPolynomialNorm p) ∧
  (∀ Q : ℕ, 1 ≤ Q → |parabolicTerm b 1 d.length Q| ≤ bf * (Q : ℝ)) ∧
  ∀ (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (g n Q : ℕ) (hg : 3 ≤ g) (_hn : 1 ≤ n), n ≤ g → 1 ≤ Q →
    |huangOrbitalExpectation G H g n (huangConvolutionTest b 1) d.length -
      huangLeadingOrbital (huangConvolutionTest b 1)| ≤ (g : ℝ) →
    (Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length)
      (wpProbability G g n) ∧
    (∫ X, actualTrace A B W g n (by unfold WP.Stable; omega) X b Q 1 d.length
      ∂wpProbability G g n) ≤ firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q)) ∧
    ∀ p : Polynomial ℝ, (Polynomial.X * p).natDegree ≤ Q →
      Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable; omega) X b Q p d.length)
        (wpProbability G g n) ∧
      Integrable (fun X => huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
        ((Q : ℝ) * d.length)) (wpProbability G g n) ∧
      (∫ X, |huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X * p))
        ((Q : ℝ) * d.length)| ∂wpProbability G g n) ≤ huangPolynomialNorm b p *
        (firstMomentConstant b I bf * ((g : ℝ) + (n : ℝ) * Q) +
          (4 * Real.pi * (g : ℝ) + 2 * Real.pi * (n : ℝ)) * I + (n : ℝ) * J * (Q : ℝ) ^ 2)

theorem sharp_first_moment_complete {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) (d : HuangPolynomialData G H A b) :
    ∃ I J bf : ℝ, FirstMomentTarget G H A b d I J bf := by
  obtain ⟨I, J, _M, hI, hJ, _hM, hb⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  obtain ⟨bf, hbf, hp⟩ := base_parabolic_linear b d.length d.length_ge_one
    ⟨d.bound, d.bound_nonneg, d.convolution_tests⟩
  have hbounds : ∀ (Q : ℕ) (p : Polynomial ℝ), 1 ≤ Q → (Polynomial.X * p).natDegree ≤ Q →
      |identityTerm b p| ≤ I * realPolynomialNorm p ∧
      |parabolicTerm b p d.length Q| ≤ J * (Q : ℝ) ^ 2 * realPolynomialNorm p := by
    intro Q p hQ hdeg
    exact ⟨(hb Q p hQ hdeg).1, (hb Q p hQ hdeg).2.1⟩
  refine ⟨I, J, bf, hI, hJ, hbf, hbounds, hp, ?_⟩
  intro B W g n Q hg hn hng hQ hbase
  let := positive_cusps_probability G g n (by unfold WP.Stable; omega) hn
  have hdeg1 : (Polynomial.X * (1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one, mul_one] using (hbounds Q 1 hQ hdeg1).1
  refine ⟨sharp_first_moment G H A B W b d I bf hI hbf hid hp g n Q hg hn hng hQ hbase, ?_⟩
  intro p hdeg
  exact absolute_orbital_first_moment G H A B W b d I J bf hI hJ hbf hbounds hp
    g n Q hg hn hng hQ hbase p hdeg

/-- Source-facing existence avoids every classically chosen common datum in
the TYPE. The common multiplier/cutoff data are genuinely constructed from
the already proved polynomial-transfer theorem, not added as a premise. -/
theorem source_sharp_first_moment {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H) (b : HuangBump) :
    ∃ (d : HuangPolynomialData G H A b) (I J bf : ℝ), FirstMomentTarget G H A b d I J bf := by
  let d := huangClassicalPolynomialData G H A b
  obtain ⟨I, J, bf, h⟩ := sharp_first_moment_complete G H A b d
  exact ⟨d, I, J, bf, h⟩

end WP.V5.Spectral.SharpFirstMoment
