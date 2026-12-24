import Papers.WP.Proof.Spectral.Huang.PositiveDensityTrace.BaseTrace
import Papers.WP.Proof.Spectral.Huang.PositiveDensityTrace.RetainedPrefix

/-! A genuine positive-trace local count bound on the original surfaces.
The fixed retained cutoff is chosen BEFORE all genera/cusp counts/surfaces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.PositiveDensityTrace
open WP.External WP.V5.Local.WPSource CriticalCountProof CriticalMeanProof DetectorProof
open SharpFirstMoment ActualPrefix MeasureTheory Polynomial Real Set Filter

lemma quotient_unit_bound (psi : ℝ → ℝ) (hpsi : ExceptionalTest psi)
    (hb : ∀ x, 0 ≤ psi x ∧ psi x ≤ 1) (x : ℝ) : |testQuotient psi x| ≤ 1 := by
  by_cases hx : x ≤ 1
  · simp only [testQuotient,exceptionalTest_zero_below_one psi hpsi x hx,zero_div,abs_zero,zero_le_one]
  · have hx1 : 1 < x := lt_of_not_ge hx
    rw [testQuotient,abs_div,abs_of_pos (by linarith : 0 < x),abs_of_nonneg (hb x).1]
    exact (div_le_one (by linarith : 0 < x)).mpr ((hb x).2.trans hx1.le)

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)

lemma actual_removed_trace_zero (b : HuangBump) (L : ℝ) (g n Q : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) : actualRemovedTrace A B W g n hs X b Q 0 L=0 := by
  have hz : huangPolynomialTest b (0 : Polynomial ℝ)=(0 : ℝ → ℝ) := by
    funext x
    simp [huangPolynomialTest]
  simp [actualRemovedTrace,actualTrace,diagonalKernel,radialKernel,hz]

include G H A B W S RH

/-- Positivity is consumed on the ACTUAL compressed smooth trace. This uses
only the old fixed-surface compression estimate, not an expected-count field. -/
theorem exists_actual_count_trace_cutoff (b : HuangBump) (d : HuangPolynomialData G H A b)
    (t : ℝ) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ Q0 : ℕ, 1 ≤ Q0 ∧ ∀ (g n : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n),
      ∀ X : G.Moduli g n (fun _ => 0),
        (huangPositiveCount S X t : ℝ) ≤
          2*actualTrace A B W g n (by unfold WP.Stable;omega) X b Q0 1 d.length := by
  obtain ⟨psi,u,htu,hu,hpsi,hbounds,hone,hzero⟩ := exists_prefix_smooth_test b t ht ht4
  obtain ⟨Q0,hQ0,hdecay⟩ := exists_retained_prefix_degree d.length t d.length_ge_one ht ht4
  refine ⟨Q0,hQ0,?_⟩
  intro g n hg hn X
  have hcomp := (smooth_compression_domination G H A B W S RH b d (testQuotient psi)
    (testQuotient_exceptional psi hpsi) g n Q0 hg hn hQ0 X).2 0 1 zero_le_one
      (fun x _hx => by simpa only [Polynomial.eval_zero,zero_sub,abs_neg] using quotient_unit_bound psi hpsi hbounds x)
  rw [actual_removed_trace_zero G H A B W b d.length g n Q0 _ X,
    sub_zero,one_mul,testQuotient_cancel psi hpsi] at hcomp
  have hlo := count_le_twice_retained_trace G H A B W S RH b d.length t u d.length_ge_one ht htu hu
    psi (fun x => (hbounds x).1) (fun ell hp hel => hone ell hp.le hel) hzero
    g n Q0 hg hn hQ0 (hdecay Q0 le_rfl) X
  exact hlo.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcomp) (by norm_num))

/-- The original source local expected-count estimate, derived from the
fixed actual orbital absolute moment rather than assumed as a count bound. -/
theorem actual_local_count_from_base_orbital (b : HuangBump) (d : HuangPolynomialData G H A b)
    (U M t : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n : ℕ) (_hg : 3 ≤ g) (_hn : 1 ≤ n),
      (n : ℝ) ≤ U*(g : ℝ) →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) d.length| ∂wpProbability G g n) ≤ M*(g : ℝ) →
      Integrable (fun X : G.Moduli g n (fun _ => 0) => (huangPositiveCount S X t : ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n t ≤ C*(g : ℝ) := by
  obtain ⟨C0,hC0,htrace⟩ := actual_trace_linear_Q_from_base_orbital G H A B W b d U M hU hM
  obtain ⟨Q0,hQ0,hpoint⟩ := exists_actual_count_trace_cutoff G H A B W S RH b d t ht ht4
  let C : ℝ := 2*C0*(1+(Q0 : ℝ))
  refine ⟨C,by dsimp [C];nlinarith [Nat.cast_nonneg (α := ℝ) Q0],?_⟩
  intro g n hg hn hnU horb
  obtain ⟨hi,hbound⟩ := htrace g n Q0 hg hn hQ0 hnU horb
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
    _ ≤ 2*(C0*(g : ℝ)*(1+(Q0 : ℝ))) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = C*(g : ℝ) := by dsimp [C];ring

end WP.V5.Spectral.PositiveDensityTrace
