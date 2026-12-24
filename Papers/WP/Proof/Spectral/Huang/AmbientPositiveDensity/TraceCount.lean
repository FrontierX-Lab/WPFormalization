import Papers.WP.Proof.Spectral.Huang.AmbientFiniteQ.Count

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.AmbientPositive
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.AmbientTransfer WP.V5.AmbientFiniteQ
open CriticalCountProof CriticalMeanProof DetectorProof
open WP.V5.Spectral.AllGenusCusp PositiveDensityTrace SharpFirstMoment ActualPrefix
open Filter MeasureTheory Polynomial Real Set
open scoped _root_.Topology
variable {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
 (H:HyperbolicCurveGeometry.{u,v,w} G)(A:AmbientRealization H) {hc:CompleteAmbient A}
 (B:SourceBundle A hc)(W:ClassicalWPSource B)
 (S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)

theorem positive_trace_linear_Q (b : HuangBump) (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
    (U M : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n Q : ℕ) (hg : 3 ≤ g) (hn : 3 ≤ n) (_hQ : 1 ≤ Q),
      (n:ℝ) ≤ U*(g:ℝ) →
      Integrable (fun X:G.Moduli g n (fun _=>0)=>huangPrimitiveOrbital H X (huangConvolutionTest b 1) L) (wpProbability G g n) →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L| ∂wpProbability G g n) ≤ M*(g : ℝ) →
      Integrable (fun X => WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 L)
        (wpProbability G g n) ∧
      (∫ X,WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q 1 L ∂wpProbability G g n) ≤
        C*(g : ℝ)*(1+(Q : ℝ)) := by
  obtain ⟨I,J,K,hI,_hJ,_hK,hscalar⟩ := deterministic_trace_scalars b L hL
    ⟨testBound,hTestBound,hTest⟩
  obtain ⟨bf,hbf,hpar⟩ := base_parabolic_linear b L hL
    ⟨testBound,hTestBound,hTest⟩
  let C : ℝ := (4*Real.pi+2*Real.pi*U)*I+U*bf+M+1
  have hCI : 0 ≤ (4*Real.pi+2*Real.pi*U)*I := by positivity
  have hCU : 0 ≤ U*bf := mul_nonneg hU hbf
  refine ⟨C,by dsimp [C];linarith,?_⟩
  intro g n Q hg hn hQ hnU hIntBase horb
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
  have harea := removed_area_source_bound g n hg (truncationHeight L Q) hY
  have hareaN : surfaceArea g n-(n : ℝ)/truncationHeight L Q ≤
      (4*Real.pi+2*Real.pi*U)*(g : ℝ) := by
    exact harea.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hnU (show (0 : ℝ) ≤ 2*Real.pi by positivity)])
  have hi : (surfaceArea g n-(n : ℝ)/truncationHeight L Q)*identityTerm b 1 ≤
      ((4*Real.pi+2*Real.pi*U)*I)*(g : ℝ) := by
    calc
      _ ≤ |surfaceArea g n-(n : ℝ)/truncationHeight L Q| *|identityTerm b 1| := by
        rw [← abs_mul]; exact le_abs_self _
      _ ≤ ((4*Real.pi+2*Real.pi*U)*(g : ℝ))*I := by
        rw [abs_of_nonneg harea.1]
        exact mul_le_mul hareaN hid (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hp : (n : ℝ)*parabolicTerm b 1 L Q ≤ (U*bf)*(g : ℝ)*(Q : ℝ) := by
    calc
      _ ≤ (n : ℝ)*|parabolicTerm b 1 L Q| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ)*(bf*(Q : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpar Q hQ) (Nat.cast_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg hbf (Nat.cast_nonneg (α := ℝ) Q)]
  have hcut := orbital_expectation_cutoff_mono G H g n (huangConvolutionTest b 1)
    L ((Q:ℝ)*L) hQL ht.2.2.2.2.2
  have ho : huangOrbitalExpectation G H g n
      (huangPolynomialTest b (Polynomial.X*(1 : Polynomial ℝ))) ((Q : ℝ)*L) ≤ M*(g : ℝ) := by
    rw [hf,← hcut]
    exact (integral_mono hIntBase hIntBase.abs (fun X => le_abs_self _)).trans horb
  rw [hEq]
  calc
    _ ≤ ((4*Real.pi+2*Real.pi*U)*I)*(g : ℝ)+(U*bf)*(g : ℝ)*(Q : ℝ)+M*(g : ℝ) :=
      add_le_add (add_le_add hi hp) ho
    _ ≤ C*(g : ℝ)*(1+(Q : ℝ)) := by
      have hn0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
      have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      dsimp [C]
      nlinarith [mul_nonneg hCI hn0,mul_nonneg hCU hn0,mul_nonneg hM hn0,
        mul_nonneg (mul_nonneg hCI hn0) hQ0,mul_nonneg (mul_nonneg hM hn0) hQ0]


include G H A B W S RH

theorem positive_local_count (b : HuangBump) (L testBound:ℝ)(hL:1 ≤ L)(hTestBound:0 ≤ testBound)
    (hTest:∀j:ℕ,1 ≤ j→HuangTest (huangConvolutionTest b j) ((j:ℝ)*L) testBound)
    (U M t : ℝ) (hU : 0 ≤ U) (hM : 0 ≤ M) (ht : 0 < t) (ht4 : t < 1/4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (g n : ℕ) (_hg : 3 ≤ g) (_hn : 3 ≤ n),
      (n:ℝ) ≤ U*(g:ℝ) →
      Integrable (fun X:G.Moduli g n (fun _=>0)=>huangPrimitiveOrbital H X (huangConvolutionTest b 1) L) (wpProbability G g n) →
      (∫ X : G.Moduli g n (fun _ => 0),
        |huangPrimitiveOrbital H X (huangConvolutionTest b 1) L| ∂wpProbability G g n) ≤ M*(g : ℝ) →
      Integrable (fun X : G.Moduli g n (fun _ => 0) => (huangPositiveCount S X t : ℝ)) (wpProbability G g n) ∧
        huangExpectedPositiveCount G S g n t ≤ C*(g : ℝ) := by
  obtain ⟨C0,hC0,htrace⟩ := positive_trace_linear_Q G H A B W b L testBound hL hTestBound hTest U M hU hM
  obtain ⟨Q0,hQ0,hpoint⟩ := exists_actual_count_trace_cutoff_all_genus G H A B W S RH b L testBound hL hTestBound hTest t ht ht4
  let C : ℝ := 2*C0*(1+(Q0 : ℝ))
  refine ⟨C,by dsimp [C];nlinarith [Nat.cast_nonneg (α := ℝ) Q0],?_⟩
  intro g n hg hn hnU hIntBase horb
  obtain ⟨hi,hbound⟩ := htrace g n Q0 hg hn hQ0 hnU hIntBase horb
  have hp := hpoint g n hn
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
    _ ≤ 2*(∫ X,WP.V5.AmbientSpectral.actualTrace A B W g n (by unfold WP.Stable;omega) X b Q0 1 L ∂wpProbability G g n) := by
      simpa only [integral_const_mul] using hmean
    _ ≤ 2*(C0*(g : ℝ)*(1+(Q0 : ℝ))) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = C*(g : ℝ) := by dsimp [C];ring


end WP.V5.Spectral.AmbientPositive
