import Papers.WP.Proof.Local.ParameterWindowLaw.ActualFactorial
import Papers.WP.Proof.Local.FiniteDensityLaw.Unimodularity
import Papers.WP.Proof.Local.UnframedMassTransport.Identification
import Papers.WP.Proof.Local.FiniteDensityParameterContinuity.Family

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators Topology NNReal
namespace WP.V5.Local.ParameterLaw
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.SurfaceRooting
open WP.V5.Local.Statements WP.V5.Local.InvariantLaw WP.V5.Local.SpatialInversion
open WP.V5.RawFibre

abbrev PositiveDensity := {lam : ℝ // 0<lam}
/-- Positive density tends to zero; no artificial law at nonpositive parameters. -/
def planeParameterFilter : Filter PositiveDensity := comap Subtype.val (𝓝[>] (0:ℝ))
/-- Positive density tends to infinity in the original real parameter. -/
def infinityParameterFilter : Filter PositiveDensity := comap Subtype.val (atTop : Filter ℝ)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The original positive-density annealed laws have a common IRS family with
actual factorial measures at every real nonnegative window cutoff. The same
scalar family gives parameter continuity and the two endpoint scalar limits. -/
theorem exists_actual_parameter_family_real_windows (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃L : ∀(_lam R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ,
    ∃LI : ∀(R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ,
    ∃eta : PositiveDensity→Measure SurfaceGroup,
      (∀p : PositiveDensity,IsSurfaceIRS (eta p) ∧
        AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
        ∀(R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j),(∀a,|f.val a|≤1)→
          (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
            ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=
            L p.val R hR j hj f) ∧
      (∀p0 : PositiveDensity,∀(R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
        ∀ᶠp : PositiveDensity in 𝓝 p0,∀f : BorelWindowTest R j,(∀a,|f.val a|≤1)→
          |L p.val R hR j hj f-
            L p0.val R hR j hj f|≤eps) ∧
      (∀(R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
        ∀ᶠp : PositiveDensity in planeParameterFilter,∀f : BorelWindowTest R j,
          (∀a,|f.val a|≤1)→|L p.val R hR j hj f|<eps) ∧
      ∀(R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
        ∀ᶠp : PositiveDensity in infinityParameterFilter,∀f : BorelWindowTest R j,
          (∀a,|f.val a|≤1)→|L p.val R hR j hj f-
            LI R hR j hj f|≤eps := by
  obtain ⟨L,LI,hMean,hCont,hPlane,hInf⟩:=
    WP.V5.Local.FiniteParameter.exists_actual_mean_with_continuity_and_endpoints (W0:=W0) (S:=S)
  have he (p : PositiveDensity) : ∃eta : Measure SurfaceGroup,IsSurfaceIRS eta ∧
      AnnealedAt SB C p.val (unframedQuotientLaw C eta) ∧
      ∀(R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (eta.map (fun Gamma=>primitiveConfigurationExact Gamma R)) j)=
          L p.val R hR j hj f := by
    obtain ⟨gs,ns,hs,hpos,hg,hd⟩:=HyperbolicLaw.exists_positive_wp_density_sequence P G p.val p.property.le
    obtain ⟨eta,heta,hInv,hprim,_,hball⟩:=FiniteDensityLaw.actual_finite_density_group_limit
      SB W0 S T MI gs ns hs hpos hg p.val p.property hd C
    let _ : IsProbabilityMeasure eta:=heta
    have hIRS:=actual_surfaceIRS_of_reframe_invariant eta hInv
    obtain ⟨mu,hmu,_⟩:=FiniteDensityLaw.actual_localTVTarget SB W0 S T MI C p.val p.property
    have heq:=UnframedMassTransport.original_annealed_law_eq_unframed
      SB C p.val mu hmu gs ns hs hpos hg hd eta heta hball
    rw [heq] at hmu
    refine ⟨eta,hIRS,hmu,?_⟩
    intro R hR j hj f hf
    have hlim : Tendsto (fun k=>prelimitWindowIntegral SB (gs k) (ns k) (hs k) R j f.val)
        atTop (𝓝 (L p.val R hR j hj f)) := by
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      obtain ⟨K,hK⟩:=hMean T MI gs ns hs hg p.val p.property hd R hR
        j hj (eps/2) (by positivity)
      filter_upwards [eventually_ge_atTop K] with k hk
      simpa only [Real.dist_eq] using (hK k hk f hf).trans_lt (by linarith : eps/2<eps)
    apply actual_factorial_reference_eq_real
      (fun k=>surfaceRootedWPLaw SB (gs k) (ns k) (hs k))
      (fun k=>surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k))
      eta R j (hprim R) f.val f.property.1
      (fun a=>by simpa only [Real.norm_eq_abs] using hf a)
    simpa only [source_expected_factorial_eq_prelimit,prelimitWindowIntegral] using hlim
  choose eta heta using he
  refine ⟨L,LI,eta,heta,?_,?_,?_⟩
  · intro p0 R hR j hj eps heps
    exact (continuous_subtype_val.continuousAt : ContinuousAt (fun p : PositiveDensity=>p.val) p0).tendsto.eventually
      (hCont p0.val p0.property R hR j hj eps heps)
  · intro R hR j hj eps heps
    exact (hPlane R hR j hj eps heps).comap (fun p : PositiveDensity=>p.val)
  · intro R hR j hj eps heps
    exact (hInf R hR j hj eps heps).comap (fun p : PositiveDensity=>p.val)

/-- The integer-window specialization of the same actual parameter family. -/
theorem exists_actual_parameter_family (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃L : ∀(_lam R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ,
    ∃LI : ∀(R : ℝ)(_hR : 0≤R)(j : ℕ)(_hj : 0<j),BorelWindowTest R j→ℝ,
    ∃eta : PositiveDensity→Measure SurfaceGroup,
      (∀p : PositiveDensity,IsSurfaceIRS (eta p) ∧
        AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
        ∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
          (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
            ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
            L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f) ∧
      (∀p0 : PositiveDensity,∀(N j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
        ∀ᶠp : PositiveDensity in 𝓝 p0,∀f : BorelWindowTest (N:ℝ) j,(∀a,|f.val a|≤1)→
          |L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f-
            L p0.val (N:ℝ) (Nat.cast_nonneg N) j hj f|≤eps) ∧
      (∀(N j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
        ∀ᶠp : PositiveDensity in planeParameterFilter,∀f : BorelWindowTest (N:ℝ) j,
          (∀a,|f.val a|≤1)→|L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f|<eps) ∧
      ∀(N j : ℕ)(hj : 0<j),∀eps : ℝ,0<eps→
        ∀ᶠp : PositiveDensity in infinityParameterFilter,∀f : BorelWindowTest (N:ℝ) j,
          (∀a,|f.val a|≤1)→|L p.val (N:ℝ) (Nat.cast_nonneg N) j hj f-
            LI (N:ℝ) (Nat.cast_nonneg N) j hj f|≤eps := by
  obtain ⟨L,LI,eta,hEta,hCont,hPlane,hInf⟩ :=
    exists_actual_parameter_family_real_windows SB W0 S T MI C
  refine ⟨L,LI,eta,?_,?_,?_,?_⟩
  · intro p
    obtain ⟨hIRS,hAnnealed,hFactorial⟩ := hEta p
    exact ⟨hIRS,hAnnealed,fun N j => hFactorial (N : ℝ) (Nat.cast_nonneg N) j⟩
  · intro p N
    exact hCont p (N : ℝ) (Nat.cast_nonneg N)
  · intro N
    exact hPlane (N : ℝ) (Nat.cast_nonneg N)
  · intro N
    exact hInf (N : ℝ) (Nat.cast_nonneg N)

end WP.V5.Local.ParameterLaw
