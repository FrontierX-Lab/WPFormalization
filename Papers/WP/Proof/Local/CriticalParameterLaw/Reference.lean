import Papers.WP.Proof.Local.ParameterWindowLaw.Family
import Papers.WP.Proof.Local.WindowConjugation.Limit
import Papers.WP.Proof.Local.FactorialGroup.GroupLimit
import Papers.WP.Proof.Local.MarkedQuotientMassTransport.Unframed

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology NNReal
namespace WP.V5.Local.CriticalParameterLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.ParameterLaw
open WP.V5.Local.Factorial.TVProof WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup WP.V5.RawFibre

/-- A genuine cofinal positive-density sequence, not a prelimit genus-zero sequence. -/
def referenceDensity (k : ℕ) : PositiveDensity:=⟨(k:ℝ)+1,by positivity⟩

theorem referenceDensity_tendsto : Tendsto (fun k=>(referenceDensity k).val) atTop atTop :=
  tendsto_atTop_mono (fun k=>by dsimp only [referenceDensity];linarith)
    tendsto_natCast_atTop_atTop

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- Actual critical-group realization of the scalar endpoint: a probability on
genuine closed discrete torsion-free groups is CONSTRUCTED. Its positive factorial
moments equal the SAME LI; no BC surface/limit/moment result is supplied as a field. -/
theorem exists_actual_critical_factorial_reference (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃L : ∀(_lam R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ,
    ∃LI : ∀(R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ,
    ∃eta : PositiveDensity→Measure SurfaceGroup,∃theta : Measure SurfaceGroup,
      (∀p : PositiveDensity,IsSurfaceIRS (eta p) ∧
        AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
        ∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
          (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
            ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
            L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f) ∧
      IsSurfaceIRS theta ∧
      (∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
          LI (N:ℝ) (Nat.cast_nonneg N) j hj f) ∧
      ∀(N j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
        ∀ᶠp : PositiveDensity in infinityParameterFilter,∀f : BorelWindowTest (N:ℝ) j,
          (∀a,|f.val a|≤1)→|L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f-
            LI (N:ℝ) (Nat.cast_nonneg N) j hj f|≤eps := by
  obtain ⟨L,LI,eta,hData,_hCont,_hPlane,hInf⟩:=exists_actual_parameter_family SB W0 S T MI C
  have hprob (p : PositiveDensity) : IsProbabilityMeasure (eta p):=(hData p).1.1
  let rho : ℕ→Measure SurfaceGroup:=fun k=>eta (referenceDensity k)
  have hrho (k : ℕ) : IsProbabilityMeasure (rho k):=hprob (referenceDensity k)
  let _ (k : ℕ) : IsProbabilityMeasure (rho k):=hrho k
  have hMean (N j : ℕ) (hj : 0<j) :
      ∀eps : ℝ,0<eps→∃K : ℕ,∀k : ℕ,K≤k→∀f : WindowTuple (N:ℝ) j→ℝ,
        Measurable f→(∀a,‖f a‖≤1)→
        |(∫a,extendWindowTest f a∂expectedFactorialMeasure
          ((rho k).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)-
          FiniteDensityLaw.extendBorelMean (LI (N:ℝ) (Nat.cast_nonneg N) j hj) f|<eps := by
    intro eps heps
    have hev:=referenceDensity_tendsto.eventually
      (show ∀ᶠlam : ℝ in atTop,∀p : PositiveDensity,p.val=lam→
        ∀f : BorelWindowTest (N:ℝ) j,(∀a,|f.val a|≤1)→
          |L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f-
            LI (N:ℝ) (Nat.cast_nonneg N) j hj f|≤eps/2 from
        eventually_comap.mp (hInf N j hj (eps/2) (by positivity)))
    obtain ⟨K,hK⟩:=eventually_atTop.mp hev
    refine ⟨K,?_⟩
    intro k hk f hf hb
    let F : BorelWindowTest (N:ℝ) j:=⟨f,hf,1,zero_le_one,
      fun a=>by simpa only [Real.norm_eq_abs] using hb a⟩
    have hF : ∀a,|F.val a|≤1:=fun a=>by simpa only [Real.norm_eq_abs] using hb a
    have he:= (hData (referenceDensity k)).2.2 N j hj F hF
    have href:=FiniteDensityLaw.extendBorelMean_apply (LI (N:ℝ) (Nat.cast_nonneg N) j hj) F
    change FiniteDensityLaw.extendBorelMean (LI (N:ℝ) (Nat.cast_nonneg N) j hj) f=LI (N:ℝ) (Nat.cast_nonneg N) j hj F at href
    rw [he,href]
    exact (hK k hk (referenceDensity k) rfl F hF).trans_lt (by linarith : eps/2<eps)
  obtain ⟨theta,htheta,hFull,_hBall⟩:=factorial_cauchy_actual_group_and_ball_limit C rho hrho (by
    intro N _hN j hj
    exact uniform_window_reference_implies_actual_factorial_tv_cauchy rho hrho (N:ℝ) j
      (FiniteDensityLaw.extendBorelMean (LI (N:ℝ) (Nat.cast_nonneg N) j (by omega)))
      (hMean N j (by omega)))
  let _ : IsProbabilityMeasure theta:=htheta
  have hInv (q : PSL2) : theta.map (fun Gamma=>reframedSurface Gamma q)=theta:=
    WP.V5.Local.WindowConjugation.conjugation_invariant_of_actual_window_tv_limits rho theta q
      (fun k=>MarkedQuotientMTP.surfaceIRS_reframe_invariant _ (hData (referenceDensity k)).1 q) hFull
  have hPrim:=actual_primitive_windows_tv_converge rho theta hFull
  refine ⟨L,LI,eta,theta,hData,actual_surfaceIRS_of_reframe_invariant theta hInv,?_,hInf⟩
  intro N j hj f hf
  apply actual_factorial_reference_eq rho hrho theta N j (hPrim (N:ℝ)) f.val f.property.1
    (fun a=>by simpa only [Real.norm_eq_abs] using hf a)
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨K,hK⟩:=hMean N j hj eps heps
  filter_upwards [eventually_ge_atTop K] with k hk
  have hh:=hK k hk f.val f.property.1 (fun a=>by simpa only [Real.norm_eq_abs] using hf a)
  simpa only [Real.dist_eq,FiniteDensityLaw.extendBorelMean_apply] using hh

end WP.V5.Local.CriticalParameterLaw
