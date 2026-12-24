import Papers.WP.Proof.Local.CriticalModelLaw.Family

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology NNReal
namespace WP.V5.Local.CriticalModelLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.ParameterLaw WP.V5.RawFibre
open WP.V5.Local.DoubleSurface WP.V5.Local.PrimitiveRecovery WP.V5.Local.FactorialGroup
open WP.V5.Local.CriticalParameterLaw WP.V5.Local.BorderedWP

/-- Actual group reconstruction from uniform integer-window factorial data.
All measure/count/zero-order/group conditions are supplied by real producers;
the source estimate stays a visible proof argument of this internal consumer. -/
theorem critical_group_of_uniform_factorials
    (C : QuotientClassicalGeometry) (eta : PositiveDensity→Measure SurfaceGroup)
    (hIRS : ∀p,IsSurfaceIRS (eta p))
    (L : PositiveDensity→∀(N j : ℕ)(_hj : 0<j),BorelWindowTest (N:ℝ) j→ℝ)
    (LI : ∀(N j : ℕ)(_hj : 0<j),BorelWindowTest (N:ℝ) j→ℝ)
    (hMoment : ∀p : PositiveDensity,∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),
      (∀a,|f.val a|≤1)→(∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=L p N j hj f)
    (hInf : ∀(N j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
      ∀ᶠp : PositiveDensity in infinityParameterFilter,∀f : BorelWindowTest (N:ℝ) j,
        (∀a,|f.val a|≤1)→|L p N j hj f-LI N j hj f|≤eps) :
    ∃theta : Measure SurfaceGroup,IsSurfaceIRS theta ∧
      (∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=LI N j hj f) ∧
      (∀N : ℕ,Tendsto (fun p : PositiveDensity=>WP.V5.Local.Factorial.totalVariationDistance
        ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
        (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))) infinityParameterFilter (𝓝 0)) ∧
      ∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>WP.V5.Local.Factorial.totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C theta) r)) infinityParameterFilter (𝓝 0) := by
  have hprob (p : PositiveDensity) : IsProbabilityMeasure (eta p):=(hIRS p).1
  let rho : ℕ→Measure SurfaceGroup:=fun k=>eta (referenceDensity k)
  have hrho (k : ℕ) : IsProbabilityMeasure (rho k):=hprob (referenceDensity k)
  let _ (k : ℕ) : IsProbabilityMeasure (rho k):=hrho k
  have hMean (N j : ℕ) (hj : 0<j) :
      ∀eps : ℝ,0<eps→∃K : ℕ,∀k : ℕ,K≤k→∀f : WindowTuple (N:ℝ) j→ℝ,
        Measurable f→(∀a,‖f a‖≤1)→
        |(∫a,extendWindowTest f a∂expectedFactorialMeasure
          ((rho k).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)-
          FiniteDensityLaw.extendBorelMean (LI N j hj) f|<eps := by
    intro eps heps
    have hev:=referenceDensity_tendsto.eventually
      (show ∀ᶠlam : ℝ in atTop,∀p : PositiveDensity,p.val=lam→
        ∀f : BorelWindowTest (N:ℝ) j,(∀a,|f.val a|≤1)→
          |L p N j hj f-LI N j hj f|≤eps/2 from
        eventually_comap.mp (hInf N j hj (eps/2) (by positivity)))
    obtain ⟨K,hK⟩:=eventually_atTop.mp hev
    refine ⟨K,?_⟩
    intro k hk f hf hb
    let F : BorelWindowTest (N:ℝ) j:=⟨f,hf,1,zero_le_one,
      fun a=>by simpa only [Real.norm_eq_abs] using hb a⟩
    have hF : ∀a,|F.val a|≤1:=fun a=>by simpa only [Real.norm_eq_abs] using hb a
    have he:=hMoment (referenceDensity k) N j hj F hF
    have href:=FiniteDensityLaw.extendBorelMean_apply (LI N j hj) F
    change FiniteDensityLaw.extendBorelMean (LI N j hj) f=LI N j hj F at href
    rw [he,href]
    exact (hK k hk (referenceDensity k) rfl F hF).trans_lt (by linarith : eps/2<eps)
  obtain ⟨theta,htheta,hFull,_hBall⟩:=factorial_cauchy_actual_group_and_ball_limit C rho hrho (by
    intro N _hN j hj
    exact uniform_window_reference_implies_actual_factorial_tv_cauchy rho hrho (N:ℝ) j
      (FiniteDensityLaw.extendBorelMean (LI N j (by omega))) (hMean N j (by omega)))
  let _ : IsProbabilityMeasure theta:=htheta
  have hInv (q : PSL2) : theta.map (fun Gamma=>reframedSurface Gamma q)=theta:=
    WP.V5.Local.WindowConjugation.conjugation_invariant_of_actual_window_tv_limits rho theta q
      (fun k=>MarkedQuotientMTP.surfaceIRS_reframe_invariant _ (hIRS (referenceDensity k)) q) hFull
  have hPrimRef:=actual_primitive_windows_tv_converge rho theta hFull
  have hCritical : ∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
      (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
        (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=LI N j hj f := by
    intro N j hj f hf
    apply actual_factorial_reference_eq rho hrho theta N j (hPrimRef (N:ℝ)) f.val f.property.1
      (fun a=>by simpa only [Real.norm_eq_abs] using hf a)
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    obtain ⟨K,hK⟩:=hMean N j hj eps heps
    filter_upwards [eventually_ge_atTop K] with k hk
    have hh:=hK k hk f.val f.property.1 (fun a=>by simpa only [Real.norm_eq_abs] using hf a)
    simpa only [Real.dist_eq,FiniteDensityLaw.extendBorelMean_apply] using hh
  have hPrim (N : ℕ) : Tendsto (fun p : PositiveDensity=>WP.V5.Local.Factorial.totalVariationDistance
      ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))
      (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ)))) infinityParameterFilter (𝓝 0) := by
    apply actual_primitive_tv_of_factorial_tv eta hprob theta N
    intro j hj
    exact actual_factorial_tv_of_uniform_reference eta hprob theta N j
      (fun p=>L p N j hj) (LI N j hj) (fun p=>hMoment p N j hj)
      (hCritical N j hj) (hInf N j hj)
  exact ⟨theta,actual_surfaceIRS_of_reframe_invariant theta hInv,hCritical,
    hPrim,actual_ball_tv_of_primitive_tv C eta hprob theta hPrim⟩

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup
          (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val))

include hF in
/-- The actual critical IRS has the literal critical functional of ANY normal
same-source represented family F. This is the exact sphere-mean handoff; no
independent Huang model, sphere law, or equality field is introduced. -/
theorem exists_actual_critical_model_law
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃eta : PositiveDensity→Measure SurfaceGroup,∃theta : Measure SurfaceGroup,
      (∀p : PositiveDensity,IsSurfaceIRS (eta p) ∧
        AnnealedAt SB C p.val (unframedQuotientLaw C (eta p))) ∧
      IsSurfaceIRS theta ∧ IsUnimodularHyperbolicLaw C (unframedQuotientLaw C theta) ∧
      (∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
          SphereFamily.criticalTotalFunctional F (N:ℝ) (Nat.cast_nonneg N) j hj f) ∧
      ∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>WP.V5.Local.Factorial.totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C theta) r)) infinityParameterFilter (𝓝 0) := by
  obtain ⟨eta,hData⟩:=exists_actual_model_family W0 S F hF T MI C
  obtain ⟨theta,hTheta,hMoment,_hPrim,hBall⟩:=critical_group_of_uniform_factorials C eta
    (fun p=>(hData p).1)
    (fun p N j hj=>WP.V5.FiniteMean.totalLimitFunctional F p.val (N:ℝ) (Nat.cast_nonneg N) j hj)
    (fun N j hj=>SphereFamily.criticalTotalFunctional F (N:ℝ) (Nat.cast_nonneg N) j hj)
    (fun p=>(hData p).2.2)
    (fun N j hj eps heps=>(SphereFamily.actual_family_infinity_uniform W0 S F hF
      (N:ℝ) (Nat.cast_nonneg N) j hj eps heps).comap (fun p : PositiveDensity=>p.val))
  exact ⟨eta,theta,fun p=>⟨(hData p).1,(hData p).2.1⟩,hTheta,
    MarkedQuotientMTP.actual_surfaceIRS_unframed_unimodular C theta hTheta,hMoment,hBall⟩

/-- The source-facing model witness is constructed internally before ALL
parameter/test choices. It includes the full original represented-family
dictionary as an OUTPUT, not an incoming paper-statistical hypothesis. -/
theorem exists_actual_critical_model
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃F : FibreFamily G,
      (∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
      (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
      (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
      F g n st L hL R hR j hj f
        ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
        WP.V5.ActualSignedFibre.signedFibre
          (WP.V5.ActualCutFibres.representedCoreGroup
            (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val)) ∧
    ∃eta : PositiveDensity→Measure SurfaceGroup,∃theta : Measure SurfaceGroup,
      (∀p : PositiveDensity,IsSurfaceIRS (eta p) ∧
        AnnealedAt SB C p.val (unframedQuotientLaw C (eta p))) ∧
      IsSurfaceIRS theta ∧ IsUnimodularHyperbolicLaw C (unframedQuotientLaw C theta) ∧
      (∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (theta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
          SphereFamily.criticalTotalFunctional F (N:ℝ) (Nat.cast_nonneg N) j hj f) ∧
      ∀r : ℝ≥0,Tendsto (fun p : PositiveDensity=>WP.V5.Local.Factorial.totalVariationDistance
        (ballLaw C (unframedQuotientLaw C (eta p)) r)
        (ballLaw C (unframedQuotientLaw C theta) r)) infinityParameterFilter (𝓝 0) := by
  obtain ⟨F,hF,_hMean⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density_model.{v,w,z} SB W0 S
  exact ⟨F,hF,exists_actual_critical_model_law W0 S F hF T MI C⟩

end WP.V5.Local.CriticalModelLaw
