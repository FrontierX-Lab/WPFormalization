import Papers.WP.Proof.Local.CriticalParameterLaw.Endpoint
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Mean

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
open WP.V5.Local.SpatialInversion WP.V5.Local.BorderedWP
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
/-- The actual uniform prelimit mean is independent of the creator of the
normal represented fibre family. This is genuine pointwise family equality,
not a new mean or matching premise. -/
theorem actual_model_source_mean
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (gs ns : ℕ→ℕ) (hs : ∀k,WP.Stable (gs k) (ns k))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun k=>(ns k:ℝ)/(gs k:ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0≤R) (j : ℕ) (hj : 0<j) :
    ∀eps : ℝ,0<eps→∃K : ℕ,∀k≥K,∀f : BorelWindowTest R j,(∀a,|f.val a|≤1)→
      |prelimitWindowIntegral SB (gs k) (ns k) (hs k) R j f.val-
        WP.V5.FiniteMean.totalLimitFunctional F lam R hR j hj f|≤eps := by
  obtain ⟨F0,hF0,hMean⟩:=WP.V5.FiniteMean.exists_actual_source_mean_finite_density_model SB W0 S
  have he : F=F0:=family_ext W0 S F F0 hF hF0
  subst F0
  exact hMean T MI gs ns hs hg lam hlam hd R hR j hj

include hF in
/-- A genuine finite-positive-density IRS family, retaining the SAME explicit
geometric F in its literal factorial moments. The source/frame limit is proved
internally; unframed AnnealedAt alone is not used to reconstruct oriented atoms. -/
theorem exists_actual_model_family
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry) :
    ∃eta : PositiveDensity→Measure SurfaceGroup,∀p : PositiveDensity,
      IsSurfaceIRS (eta p) ∧ AnnealedAt SB C p.val (unframedQuotientLaw C (eta p)) ∧
      ∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          ((eta p).map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
          WP.V5.FiniteMean.totalLimitFunctional F p.val (N:ℝ) (Nat.cast_nonneg N) j hj f := by
  have he (p : PositiveDensity) : ∃eta : Measure SurfaceGroup,
      IsSurfaceIRS eta ∧ AnnealedAt SB C p.val (unframedQuotientLaw C eta) ∧
      ∀(N j : ℕ)(hj : 0<j)(f : BorelWindowTest (N:ℝ) j),(∀a,|f.val a|≤1)→
        (∫a,extendWindowTest f.val a∂expectedFactorialMeasure
          (eta.map (fun Gamma=>primitiveConfigurationExact Gamma (N:ℝ))) j)=
          WP.V5.FiniteMean.totalLimitFunctional F p.val (N:ℝ) (Nat.cast_nonneg N) j hj f := by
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
    intro N j hj f hf
    have hlim : Tendsto (fun k=>prelimitWindowIntegral SB (gs k) (ns k) (hs k) (N:ℝ) j f.val)
        atTop (𝓝 (WP.V5.FiniteMean.totalLimitFunctional F p.val (N:ℝ) (Nat.cast_nonneg N) j hj f)) := by
      apply Metric.tendsto_nhds.mpr
      intro eps heps
      obtain ⟨K,hK⟩:=actual_model_source_mean W0 S F hF T MI gs ns hs hg p.val p.property hd
        (N:ℝ) (Nat.cast_nonneg N) j hj (eps/2) (by positivity)
      filter_upwards [eventually_ge_atTop K] with k hk
      simpa only [Real.dist_eq] using (hK k hk f hf).trans_lt (by linarith : eps/2<eps)
    apply actual_factorial_reference_eq
      (fun k=>surfaceRootedWPLaw SB (gs k) (ns k) (hs k))
      (fun k=>surfaceRootedWPLaw_isProbability SB (gs k) (ns k) (hs k) (hpos k))
      eta N j (hprim (N:ℝ)) f.val f.property.1
      (fun a=>by simpa only [Real.norm_eq_abs] using hf a)
    simpa only [source_expected_factorial_eq_prelimit,prelimitWindowIntegral] using hlim
  choose eta heta using he
  exact ⟨eta,heta⟩

end WP.V5.Local.CriticalModelLaw
