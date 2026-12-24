import Papers.WP.Proof.Local.CriticalParameterLaw.Reference
import Papers.WP.Proof.Local.ParameterWindowLaw.Source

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
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.ParameterLaw WP.V5.RawFibre
open WP.V5.Local.DoubleSurface
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The SAME constructed critical IRS is the fixed-window and actual metric-ball
TV endpoint of ONE genuine finite-positive-density family. The critical factorial
functional is recorded explicitly; no Brownian/sphere identification is assumed. -/
theorem exists_actual_critical_window_ball_endpoint (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃LI : ∀(R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ,
    ∃eta : PositiveDensity→Measure SurfaceGroup,∃theta : Measure SurfaceGroup,
      (∀p : PositiveDensity,IsSurfaceIRS (eta p) ∧
        AnnealedAt SB C p.val (unframedQuotientLaw C (eta p))) ∧
      IsSurfaceIRS theta ∧ IsUnimodularHyperbolicLaw C (unframedQuotientLaw C theta) ∧
      (∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
          LI (N:ℝ) (Nat.cast_nonneg N) j hj f) ∧
      (∀N : ℕ,Tendsto (fun p : PositiveDensity=>totalVariationDistance
        ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
        (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))))
        infinityParameterFilter (𝓝 0)) ∧
      ∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C theta) r)) infinityParameterFilter (𝓝 0) := by
  obtain ⟨L,LI,eta,theta,hData,hTheta,hMoment,hInf⟩:=
    exists_actual_critical_factorial_reference SB W0 S T MI C
  have hprob (p : PositiveDensity) : IsProbabilityMeasure (eta p):=(hData p).1.1
  let _ : IsProbabilityMeasure theta:=hTheta.1
  have hPrim (N : ℕ) : Tendsto (fun p : PositiveDensity=>totalVariationDistance
      ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))))
      infinityParameterFilter (𝓝 0) := by
    apply actual_primitive_tv_of_factorial_tv eta hprob theta N
    intro j hj
    exact actual_factorial_tv_of_uniform_reference eta hprob theta N j
      (fun p f=>L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f)
      (LI (N:ℝ) (Nat.cast_nonneg N) j hj)
      (fun p=>(hData p).2.2 N j hj) (hMoment N j hj) (hInf N j hj)
  exact ⟨LI,eta,theta,fun p=>⟨(hData p).1,(hData p).2.1⟩,hTheta,
    MarkedQuotientMTP.actual_surfaceIRS_unframed_unimodular C theta hTheta,hMoment,
    hPrim,actual_ball_tv_of_primitive_tv C eta hprob theta hPrim⟩

/-- The critical endpoint applies to EVERY original annealed family, not only
framed lifts supplied as candidates. Equality follows from the genuine annealed
uniqueness theorem, without a measurable choice of representatives. -/
theorem exists_original_annealed_critical_endpoint (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃theta : Measure SurfaceGroup,IsSurfaceIRS theta ∧
      IsUnimodularHyperbolicLaw C (unframedQuotientLaw C theta) ∧
      ∀laws : PositiveDensity→Measure (HyperbolicClass C),
        (∀p,AnnealedAt SB C p.val (laws p))→∀r : ℝ≥0,
        Tendsto (fun p : PositiveDensity=>totalVariationDistance
          (ballLaw C (laws p) r) (ballLaw C (unframedQuotientLaw C theta) r))
          infinityParameterFilter (𝓝 0) := by
  obtain ⟨_LI,eta,theta,hData,hTheta,hMTP,_hMoment,_hPrim,hBall⟩:=
    exists_actual_critical_window_ball_endpoint SB W0 S T MI C
  refine ⟨theta,hTheta,hMTP,?_⟩
  intro laws hlaws r
  have heq (p : PositiveDensity) : laws p=unframedQuotientLaw C (eta p):=
    HyperbolicLaw.annealedAt_at_most_one SB C p.val p.property.le _ _ (hlaws p) (hData p).2
  simpa only [heq] using hBall r

end WP.V5.Local.CriticalParameterLaw
