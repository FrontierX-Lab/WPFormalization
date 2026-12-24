import Papers.WP.Proof.Spectral.Huang.Classical.HuangTraceScalars

noncomputable section
universe u v w
namespace WP.V5.Spectral.DetectorProof
open WP.External WP.V5.Local.WPSource Set MeasureTheory Real Polynomial
open CriticalCountProof
variable {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

/-- The exact geometric identity plus the given ALL-test orbital integrability
proves actual truncated-trace integrability, without a genus asymptotic input. -/
theorem trace_integrable_and_expectation (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (p : Polynomial ℝ) (hdeg : (Polynomial.X*p).natDegree ≤ Q) :
    Integrable (fun X => actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length)
      (wpProbability G g n) ∧
    (∫X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length ∂wpProbability G g n) =
      (surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p+
      (n:ℝ)*parabolicTerm b p d.length Q+
      huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*d.length)-
      (1-(n:ℝ)/(surfaceArea g n*truncationHeight d.length Q))*(Polynomial.X*p).eval (huangMultiplierA b) := by
  let f := huangPolynomialTest b (Polynomial.X*p)
  let T := (Q:ℝ)*d.length
  let c := (surfaceArea g n-(n:ℝ)/truncationHeight d.length Q)*identityTerm b p+
    (n:ℝ)*parabolicTerm b p d.length Q-
    (1-(n:ℝ)/(surfaceArea g n*truncationHeight d.length Q))*(Polynomial.X*p).eval (huangMultiplierA b)
  have ht := polynomial_test_admissible b d.length d.bound (by linarith [d.length_ge_one])
    d.bound_nonneg d.convolution_tests (Polynomial.X*p) Q hdeg
  have ho := A.orbital_integrable g n hg f T _ ht
  have hc : Integrable (fun _ : G.Moduli g n (fun _=>0) => c) (wpProbability G g n) := integrable_const c
  have he : (fun X => actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length) =
      (fun X => huangPrimitiveOrbital H X f T+c) := by
    funext X
    rw [exact_removed_trace G H A B W b d g n Q hg hn hQ p hdeg X]
    dsimp [f,T,c]
    ring
  rw [he]
  refine ⟨ho.add hc,?_⟩
  rw [integral_add ho hc]
  simp only [integral_const,probReal_univ,one_smul]
  change huangOrbitalExpectation G H g n f T+c = _
  dsimp [f,T,c]
  ring

/-- Finite low-spectrum counting is measurable by the explicit source event
fields; pointwise detector domination and actual trace integrability then prove
integrability of the count itself. No expected-count estimate is assumed. -/
theorem expected_count_le_four_trace (S : SpectralGeometry H)
    (b : HuangBump) (d : HuangPolynomialData G H A b)
    (g n Q : ℕ) (hg : 3 ≤ g) (hn : 1 ≤ n) (hQ : 1 ≤ Q)
    [IsProbabilityMeasure (wpProbability G g n)]
    (p : Polynomial ℝ) (hdeg : (Polynomial.X*p).natDegree ≤ Q) (t : ℝ)
    (hpoint : ∀X:G.Moduli g n (fun _=>0),(huangPositiveCount S X t:ℝ) ≤
      4*actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length) :
    Integrable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G g n) ∧
      huangExpectedPositiveCount G S g n t ≤
        4*(∫X,actualRemovedTrace A B W g n (by unfold WP.Stable;omega) X b Q p d.length ∂wpProbability G g n) := by
  have ht := (trace_integrable_and_expectation G H A B W b d g n Q hg hn hQ p hdeg).1
  have ht4 := ht.const_mul 4
  have hmeas : AEStronglyMeasurable (fun X:G.Moduli g n (fun _=>0) => (huangPositiveCount S X t:ℝ))
      (wpProbability G g n) := ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
        (measurable_positiveCount S g n t)).aestronglyMeasurable
  have hi : Integrable (fun X => (huangPositiveCount S X t:ℝ)) (wpProbability G g n) := by
    apply ht4.mono' hmeas
    exact Filter.Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hpoint X
  refine ⟨hi,?_⟩
  have hh := integral_mono hi ht4 hpoint
  simpa only [huangExpectedPositiveCount,integral_const_mul] using hh

end WP.V5.Spectral.DetectorProof
