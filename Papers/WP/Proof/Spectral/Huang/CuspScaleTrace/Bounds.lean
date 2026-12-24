import Papers.WP.Proof.Spectral.Huang.PositiveDensityTrace.Count
import Papers.WP.Proof.Spectral.Huang.Mean.ActualTraceMoment
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpFirstMomentScalars
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

/-! The SAME actual positive trace on the cusp normalization n, when g<=n.
The sole observable premise is a base orbital absolute moment on that SAME
scale. This is a reduction helper; its statistical premise must be supplied
by the actual full orbital L1 theorem before a spectral limit is claimed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.DenseTrace
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
open SharpFirstMoment MeasureTheory Polynomial Real Set

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

/-- The only expected observable premise is the original fixed physical h
orbital absolute first moment. The actual trace and cutoff remain literal. -/
theorem actual_trace_linear_Q_on_cusp_scale (b : HuangBump) (d : HuangPolynomialData G H A b)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n Q : ℕ) (hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q),
      g ≤ n →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(n : ℝ) →
      Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length)
        (wpProbability G g n) ∧
      (∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∂wpProbability G g n) ≤
        C*(n : ℝ)*(1+(Q : ℝ)) := by
  obtain ⟨I,J,K,hI,_hJ,_hK,hscalar⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  obtain ⟨bf,hbf,hpar⟩ := base_parabolic_linear b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  let C : ℝ := (6*Real.pi)*I+bf+M+1
  have hCI : 0 ≤ (6*Real.pi)*I := by positivity
  have hCU : 0 ≤ bf := hbf
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro g n Q hg hn hQ hgn horb
  have hgnR : (g : ℝ) ≤ n := by exact_mod_cast hgn
  let : IsProbabilityMeasure (wpProbability G g n) := positive_cusps_probability G g n (by unfold WP.Stable;omega) hn
  have hdegree : (Polynomial.X*(1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  obtain ⟨hInt,hEq⟩ := full_trace_integrable_expectation G H A B W b d g n Q hg hn hQ 1 hdegree
  refine ⟨hInt,?_⟩
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one,mul_one] using (hscalar Q 1 hQ hdegree).1
  have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
  have harea := removed_area_source_bound g n hg (truncationHeight d.length Q) hY
  have hareaN : surfaceArea g n-(n : ℝ)/truncationHeight d.length Q ≤
      (6*Real.pi)*(n : ℝ) := by
    exact harea.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hgnR (show (0 : ℝ) ≤ 4*Real.pi by positivity)])
  have hi : (surfaceArea g n-(n : ℝ)/truncationHeight d.length Q)*identityTerm b 1 ≤
      ((6*Real.pi)*I)*(n : ℝ) := by
    calc
      _ ≤ |surfaceArea g n-(n : ℝ)/truncationHeight d.length Q| *|identityTerm b 1| := by
        rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((6*Real.pi)*(n : ℝ))*I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul hareaN hid (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hp : (n : ℝ)*parabolicTerm b 1 d.length Q ≤ bf*(n : ℝ)*(Q : ℝ) := by
    calc
      _ ≤ (n : ℝ)*|parabolicTerm b 1 d.length Q| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ)*(bf*(Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpar Q hQ) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hQL : d.length ≤ (Q : ℝ)*d.length := by
    have hh : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith [d.length_ge_one]
  have ht := d.convolution_tests 1 le_rfl
  simp only [Nat.cast_one,one_mul] at ht
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    d.length ((Q : ℝ)*d.length) hQL ht.2.2.2.2.2
  have hf : huangPolynomialTest b (Polynomial.X*(1 : Polynomial ℝ))=huangConvolutionTest b 1 := by
    simpa only [mul_one,pow_one] using polynomialTest_X_pow b 1
  have ho : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X*(1 : Polynomial ℝ))) ((Q : ℝ)*d.length) ≤ M*(n : ℝ) := by
    rw [hf,← hcut]
    exact (integral_mono (A.orbital_integrable g n hg _ _ _ ht)
      (A.orbital_integrable g n hg _ _ _ ht).abs (fun X => le_abs_self _)).trans horb
  rw [hEq]
  calc
    _ ≤ ((6*Real.pi)*I)*(n : ℝ)+bf*(n : ℝ)*(Q : ℝ)+M*(n : ℝ) :=
      add_le_add (add_le_add hi hp) ho
    _ ≤ C*(n : ℝ)*(1+(Q : ℝ)) := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      dsimp [C]
      nlinarith [mul_nonneg hCI hn0,mul_nonneg hCU hn0,mul_nonneg hM hn0,
        mul_nonneg (mul_nonneg hCI hn0) hQ0,mul_nonneg (mul_nonneg hM hn0) hQ0]

open WP.V5.Spectral.PositiveDensityTrace
variable (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include G H A B W S RH

/-- The original source local expected-count estimate, derived from the
fixed actual orbital absolute moment rather than assumed as a count bound. -/
theorem actual_local_count_on_cusp_scale (b : HuangBump) (d : HuangPolynomialData G H A b)
    (M t : ℝ) (hM : 0 ≤ M) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n),
      g ≤ n →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(n : ℝ) →
      Integrable (fun X : G.Moduli g n (fun _ => 0) => (huangPositiveCount S X t : ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n t ≤ C*(n : ℝ) := by
  obtain ⟨C0,hC0,htrace⟩ := actual_trace_linear_Q_on_cusp_scale G H A B W b d M hM
  obtain ⟨Q0,hQ0,hpoint⟩ := exists_actual_count_trace_cutoff G H A B W S RH b d t ht ht4
  let C : ℝ := 2*C0*(1+(Q0 : ℝ))
  refine ⟨C,by dsimp [C];nlinarith [Nat.cast_nonneg (α := ℝ) Q0],?_⟩
  intro g n hg hn hgn horb
  obtain ⟨hi,hbound⟩ := htrace g n Q0 hg hn hQ0 hgn horb
  have hp := hpoint g n hg hn
  have hmeas : AEStronglyMeasurable (fun X : G.Moduli g n (fun _ => 0) =>
      (huangPositiveCount S X t : ℝ)) (wpProbability G g n) := ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp
    (measurable_positiveCount S g n t)).aestronglyMeasurable
  have hcount : Integrable (fun X : G.Moduli g n (fun _ => 0) => (huangPositiveCount S X t : ℝ))
      (wpProbability G g n) := by
    apply (hi.const_mul 2).mono' hmeas
    exact ae_of_all _ (fun X => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact hp X)
  refine ⟨hcount,?_⟩
  have hmean := integral_mono hcount (hi.const_mul 2) hp
  change (∫ X, (huangPositiveCount S X t : ℝ) ∂wpProbability G g n) ≤ _
  calc
    _ ≤ 2*(∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q0 1 d.length ∂wpProbability G g n) := by
      simpa only [integral_const_mul] using hmean
    _ ≤ 2*(C0*(n : ℝ)*(1+(Q0 : ℝ))) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = C*(n : ℝ) := by dsimp [C];ring


end WP.V5.Spectral.DenseTrace
