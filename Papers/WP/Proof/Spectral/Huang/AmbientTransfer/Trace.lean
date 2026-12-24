import Papers.WP.Proof.External.Classical.HuangAmbientTraceScopes
import Papers.WP.Proof.Local.AllGenusCuspPrefix.Area
import Papers.WP.Proof.Spectral.Huang.CuspScaleTrace.Bounds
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
namespace WP.V5.AmbientTransfer
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Spectral WP.V5.AmbientSpectral CriticalCountProof CriticalMeanProof DetectorProof
open WP.V5.Spectral.AllGenusCusp
open Filter SharpFirstMoment MeasureTheory Polynomial Real Set

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (A : AmbientRealization H) {hc : CompleteAmbient A}
  (B : WP.V5.Local.Joint.SourceBundle A hc) (W : ClassicalWPSource B)

/-- Exact full trace and WP integrability from the SAME actual orbital
integrability. No global legacy carrier-result projection is used. -/
theorem full_trace_integrable_expectation_all_genus (b:HuangBump)
 (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)(g n Q:ℕ)(hn:3≤ n)(hQ:1≤ Q)
 [IsProbabilityMeasure (wpProbability G g n)](p:Polynomial ℝ)
 (hdeg:(Polynomial.X*p).natDegree≤ Q)
 (hOrb:Integrable (fun X:G.Moduli g n (fun _=>0)=>
  huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L))
  (wpProbability G g n)):
 Integrable (fun X=>WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q p L)
  (wpProbability G g n) ∧
 (∫X,WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q p L
   ∂wpProbability G g n)=
 (surfaceArea g n-(n:ℝ)/truncationHeight L Q)*identityTerm b p+
 (n:ℝ)*parabolicTerm b p L Q+
 huangOrbitalExpectation G H g n (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L):=by
 have he:∀X:G.Moduli g n (fun _=>0),
  WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q p L=
  (surfaceArea g n-(n:ℝ)/truncationHeight L Q)*identityTerm b p+
  (n:ℝ)*parabolicTerm b p L Q+
  huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L):=by
  intro X
  have hh:=WP.V5.AmbientSpectral.Classical.exact_removed_trace G H A B W
   b L testBound hL hTestBound hTest g n Q (by unfold WP.Stable;omega) hn hQ p hdeg X
  dsimp only [WP.V5.AmbientSpectral.actualRemovedTrace] at hh
  linarith
 have hh:Integrable (fun X:G.Moduli g n (fun _=>0)=>
  (surfaceArea g n-(n:ℝ)/truncationHeight L Q)*identityTerm b p+
  (n:ℝ)*parabolicTerm b p L Q+
  huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*p)) ((Q:ℝ)*L))
  (wpProbability G g n):=(integrable_const _).add hOrb
 refine ⟨hh.congr (Eventually.of_forall (fun X=>(he X).symm)),?_⟩
 simp_rw [he]
 rw [integral_add (integrable_const _) hOrb,integral_const,probReal_univ,one_smul]
 rfl

/-- The only expected observable premise is the original fixed physical h
orbital absolute first moment. The actual trace and cutoff remain literal. -/
theorem actual_trace_linear_Q_all_genus (b : HuangBump) (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n Q : ℕ) (hn : 3 ≤ n) (_hQ : 1 ≤ Q),
      g ≤ n →
      Integrable (fun X:G.Moduli g n (fun _=>0)=>huangPrimitiveOrbital H X (huangConvolutionTest b 1) L) (wpProbability G g n) →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L| ∂wpProbability G g n) ≤ M*(n : ℝ) →
      Integrable (fun X => WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 L)
        (wpProbability G g n) ∧
      (∫ X,WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 L ∂wpProbability G g n) ≤
        C*(n : ℝ)*(1+(Q : ℝ)) := by
  obtain ⟨I,J,K,hI,_hJ,_hK,hscalar⟩ := deterministic_trace_scalars b L hL
    ⟨testBound,hTestBound,hTest⟩
  obtain ⟨bf,hbf,hpar⟩ := base_parabolic_linear b L hL
    ⟨testBound,hTestBound,hTest⟩
  let C : ℝ := (6*Real.pi)*I+bf+M+1
  have hCI : 0 ≤ (6*Real.pi)*I := by positivity
  have hCU : 0 ≤ bf := hbf
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro g n Q hn hQ hgn hIntBase horb
  have hgnR : (g : ℝ) ≤ n := by exact_mod_cast hgn
  let : IsProbabilityMeasure (wpProbability G g n) := positive_cusps_probability G g n (by unfold WP.Stable;omega) (by omega)
  have hdegree : (Polynomial.X*(1 : Polynomial ℝ)).natDegree ≤ Q := by simpa using hQ
  have hQL : L ≤ (Q:ℝ)*L:=by
    have hh:(1:ℝ)≤ Q:=by exact_mod_cast hQ
    nlinarith [hL]
  have ht := hTest 1 le_rfl
  simp only [Nat.cast_one,one_mul] at ht
  have hf : huangPolynomialTest b (Polynomial.X*(1:Polynomial ℝ))=huangConvolutionTest b 1:=by
    simpa only [mul_one,pow_one] using polynomialTest_X_pow b 1
  have hIntQ:Integrable (fun X:G.Moduli g n (fun _=>0)=>
    huangPrimitiveOrbital H X (huangPolynomialTest b (Polynomial.X*(1:Polynomial ℝ))) ((Q:ℝ)*L))
    (wpProbability G g n):=by
    apply hIntBase.congr
    exact Eventually.of_forall (fun X=>by
      rw [hf]
      exact huangPrimitiveOrbital_cutoff_mono H X _ hQL ht.2.2.2.2.2)
  obtain ⟨hInt,hEq⟩ := full_trace_integrable_expectation_all_genus G H A B W b L testBound hL hTestBound hTest g n Q hn hQ 1 hdegree hIntQ
  refine ⟨hInt,?_⟩
  have hid : |identityTerm b 1| ≤ I := by
    simpa only [realPolynomialNorm_one,mul_one] using (hscalar Q 1 hQ hdegree).1
  have hY := truncationHeight_ge_one L Q (by linarith [hL])
  have harea := removed_area_source_bound_cusp g n hn (truncationHeight L Q) hY
  have hareaN : surfaceArea g n-(n : ℝ)/truncationHeight L Q ≤
      (6*Real.pi)*(n : ℝ) := by
    exact harea.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hgnR (show (0 : ℝ) ≤ 4*Real.pi by positivity)])
  have hi : (surfaceArea g n-(n : ℝ)/truncationHeight L Q)*identityTerm b 1 ≤
      ((6*Real.pi)*I)*(n : ℝ) := by
    calc
      _ ≤ |surfaceArea g n-(n : ℝ)/truncationHeight L Q| *|identityTerm b 1| := by
        rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((6*Real.pi)*(n : ℝ))*I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul hareaN hid (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hp : (n : ℝ)*parabolicTerm b 1 L Q ≤ bf*(n : ℝ)*(Q : ℝ) := by
    calc
      _ ≤ (n : ℝ)*|parabolicTerm b 1 L Q| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ)*(bf*(Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpar Q hQ) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    L ((Q:ℝ)*L) hQL ht.2.2.2.2.2
  have ho : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X*(1 : Polynomial ℝ))) ((Q : ℝ)*L) ≤ M*(n : ℝ) := by
    rw [hf,← hcut]
    exact (integral_mono hIntBase hIntBase.abs (fun X => le_abs_self _)).trans horb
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

end WP.V5.AmbientTransfer
