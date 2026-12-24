import Papers.WP.Proof.Spectral.Huang.Mean.ActualTraceMoment
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpFirstMomentScalars
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualPolynomial.Complete

/-! The actual fixed-base orbital estimate gives the ORIGINAL linear-Q
positive trace budget on arbitrary bounded cusp/genus density intervals.
The old n<=g critical first-moment theorem is not used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityTrace
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
open SharpFirstMoment MeasureTheory Polynomial Real Set

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)

/-- The only expected observable premise is the original fixed physical h
orbital absolute first moment. The actual trace and cutoff remain literal. -/
theorem actual_trace_linear_Q_from_base_orbital (b : HuangBump) (d : HuangPolynomialData G H A b)
    (U M : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n Q : ℕ) (hg : 3 ≤ g) (_hn : 1 ≤ n) (_hQ : 1 ≤ Q),
      (n : ℝ) ≤ U*(g : ℝ) →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(g : ℝ) →
      Integrable (fun X => actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length)
        (wpProbability G g n) ∧
      (∫ X,actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 d.length ∂wpProbability G g n) ≤
        C*(g : ℝ)*(1+(Q : ℝ)) := by
  obtain ⟨I,J,K,hI,_hJ,_hK,hscalar⟩ := deterministic_trace_scalars b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  obtain ⟨bf,hbf,hpar⟩ := base_parabolic_linear b d.length d.length_ge_one
    ⟨d.bound,d.bound_nonneg,d.convolution_tests⟩
  let C : ℝ := (4*Real.pi+2*Real.pi*U)*I+U*bf+M+1
  have hCI : 0 ≤ (4*Real.pi+2*Real.pi*U)*I := by positivity
  have hCU : 0 ≤ U*bf := mul_nonneg hU hbf
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro g n Q hg hn hQ hnU horb
  let : IsProbabilityMeasure (wpProbability G g n) := positive_cusps_probability G g n (by unfold WP.Stable;omega) hn
  have hdegree : (Polynomial.X*(1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  obtain ⟨hInt,hEq⟩ := full_trace_integrable_expectation G H A B W b d g n Q hg hn hQ 1 hdegree
  refine ⟨hInt,?_⟩
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one,mul_one] using (hscalar Q 1 hQ hdegree).1
  have hY := truncationHeight_ge_one d.length Q (by linarith [d.length_ge_one])
  have harea := removed_area_source_bound g n hg (truncationHeight d.length Q) hY
  have hareaU : surfaceArea g n-(n : ℝ)/truncationHeight d.length Q ≤
      (4*Real.pi+2*Real.pi*U)*(g : ℝ) := by
    exact harea.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hnU (show (0 : ℝ) ≤ 2*Real.pi by positivity)])
  have hi : (surfaceArea g n-(n : ℝ)/truncationHeight d.length Q)*identityTerm b 1 ≤
      ((4*Real.pi+2*Real.pi*U)*I)*(g : ℝ) := by
    calc
      _ ≤ |surfaceArea g n-(n : ℝ)/truncationHeight d.length Q| *|identityTerm b 1| := by
        rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((4*Real.pi+2*Real.pi*U)*(g : ℝ))*I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul hareaU hid (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hp : (n : ℝ)*parabolicTerm b 1 d.length Q ≤ (U*bf)*(g : ℝ)*(Q : ℝ) := by
    calc
      _ ≤ (n : ℝ)*|parabolicTerm b 1 d.length Q| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ)*(bf*(Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpar Q hQ) (Nat.cast_nonneg _)
      _ ≤ (U*(g : ℝ))*(bf*(Q : ℝ)) := mul_le_mul_of_nonneg_right hnU (by positivity)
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
      (huangPolynomialTest b (Polynomial.X*(1 : Polynomial ℝ))) ((Q : ℝ)*d.length) ≤ M*(g : ℝ) := by
    rw [hf,← hcut]
    exact (integral_mono (A.orbital_integrable g n hg _ _ _ ht)
      (A.orbital_integrable g n hg _ _ _ ht).abs (fun X => le_abs_self _)).trans horb
  rw [hEq]
  calc
    _ ≤ ((4*Real.pi+2*Real.pi*U)*I)*(g : ℝ)+(U*bf)*(g : ℝ)*(Q : ℝ)+M*(g : ℝ) :=
      add_le_add (add_le_add hi hp) ho
    _ ≤ C*(g : ℝ)*(1+(Q : ℝ)) := by
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      dsimp [C]
      nlinarith [mul_nonneg hCI hg0,mul_nonneg hCU hg0,mul_nonneg hM hg0,
        mul_nonneg (mul_nonneg hCI hg0) hQ0,mul_nonneg (mul_nonneg hM hg0) hQ0]

end WP.V5.Spectral.PositiveDensityTrace
