import Papers.WP.Proof.Local.AnnularSecondMoment.Source
import Papers.WP.Proof.Local.ActualFactorialConcentration.Parts
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Parts
import Papers.WP.Proof.Local.SpatialFactorialInversion.ConditionalStatistics
import Papers.WP.Proof.Local.TupleIntegral.PrelimitIdentity
import Papers.WP.Proof.Local.FiniteFactorial.ZeroOrder

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.RealFactorialConcentration
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.SpatialInversion
open WP.V5.Local.SamplingFamily WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local.FactorialConcentration
open WP.V5.Local.ParabolicMean WP.V5.Local.AnnularVariance WP.V5.FiniteMean
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CyclicModels
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- Literal original area-rooted empirical factorial statistic at a REAL
radius. No limit, expectation or variance is part of the definition. -/
def empiricalStatistic (B:SourceBundle A hc)(g n:ℕ)(hs:WP.Stable g n)
    (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ)(X:G.Moduli g n (fun _=>0)) : ℝ :=
  ∫a,extendWindowTest f a∂expectedFactorialMeasure
    (surfaceConfigurationLaw (B.cofiniteGroup g n hs X) R) j

theorem measurable_empiricalStatistic (B:SourceBundle A hc)(g n:ℕ)(hs:WP.Stable g n)
    (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ)(hf:Measurable f) :
    Measurable (empiricalStatistic B g n hs R j f) := by
  let K : ProbabilityTheory.Kernel (G.Moduli g n (fun _=>0)) (Fin j→PSL2) := {
    toFun:=fun X=>expectedFactorialMeasure (surfaceConfigurationLaw (B.cofiniteGroup g n hs X) R) j
    measurable':=(Measure.measurable_bind' (ExpectedProof.measurable_orderedFactorialMeasure j)).comp
      ((primitiveSamplingMeasurability B).family g n hs R) }
  exact ((measurable_extendWindowTest f hf).stronglyMeasurable.integral_kernel (κ:=K)).measurable

/-- The existing geometric packing theorem applies directly at every real
nonnegative radius, before any genus/cusp index or random test. -/
theorem surface_real_factorial_finite (B:SourceBundle A hc)(Γ:CofiniteSurfaceGroup)
    (R:ℝ)(hR:0≤R)(j:ℕ) :
    IsFiniteMeasure (expectedFactorialMeasure (surfaceConfigurationLaw Γ R) j) := by
  let _ : IsProbabilityMeasure (surfaceConfigurationLaw Γ R):=surfaceConfigurationLaw_probability Γ R
  obtain ⟨M,hM⟩:=frameConfiguration_uniform_cap R hR
  exact ExpectedProof.expectedFactorialMeasure_finite _ M
    (surfaceConfigurationLaw_ae_cap B (primitiveSamplingMeasurability B) R M hM Γ) j

theorem empiricalStatistic_uniform_bound (B:SourceBundle A hc)
    (R:ℝ)(hR:0≤R)(j:ℕ)(f:WindowTuple R j→ℝ)(K:ℝ)(hK:0≤K)
    (hf:∀a,‖f a‖≤K) : ∃D:ℝ,0≤D ∧ ∀g n:ℕ,∀hs:WP.Stable g n,
      ∀X:G.Moduli g n (fun _=>0),‖empiricalStatistic B g n hs R j f X‖≤D := by
  obtain ⟨M,hM⟩:=frameConfiguration_uniform_cap R hR
  refine ⟨K*(M.descFactorial j:ℝ),by positivity,?_⟩
  intro g n hs X
  let Γ:=B.cofiniteGroup g n hs X
  let ν:=surfaceConfigurationLaw Γ R
  let _ : IsProbabilityMeasure ν:=surfaceConfigurationLaw_probability Γ R
  have hcap:=surfaceConfigurationLaw_ae_cap B (primitiveSamplingMeasurability B) R M hM Γ
  let _ : IsFiniteMeasure (expectedFactorialMeasure ν j):=
    ExpectedProof.expectedFactorialMeasure_finite ν M hcap j
  have hm:(expectedFactorialMeasure ν j).real univ≤(M.descFactorial j:ℝ) := by
    have hh:=ExpectedProof.expectedFactorialMeasure_univ_le ν M hcap j
    simpa only [measureReal_def,ENNReal.toReal_natCast] using
      ENNReal.toReal_mono (ENNReal.natCast_ne_top (M.descFactorial j)) hh
  exact (norm_integral_le_of_norm_le_const
    (ae_of_all _ (extendWindowTest_bound f K hK hf))).trans
      (mul_le_mul_of_nonneg_left hm hK)

theorem empiricalStatistic_memLp (B:SourceBundle A hc)(g n:ℕ)(hs:WP.Stable g n)
    (R:ℝ)(hR:0≤R)(j:ℕ)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (K:ℝ)(hK:0≤K)(hb:∀a,‖f a‖≤K)(p:ℝ≥0∞) :
    MemLp (empiricalStatistic B g n hs R j f) p (wpProbability G g n) := by
  let _ := source_wp_probability (G:=G) g n hs
  obtain ⟨D,_hD,hbound⟩:=empiricalStatistic_uniform_bound B R hR j f K hK hb
  exact MemLp.of_bound (measurable_empiricalStatistic B g n hs R j f hf).aestronglyMeasurable D
    (ae_of_all _ (hbound g n hs))

theorem empirical_three_term (SB:SourceBundle A hc)
    (W0:ClassicalWPSource SB)(g n:ℕ)(hs:WP.Stable g n)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)(hf:Measurable f)
    (K:ℝ)(hK:0≤K)(hb:∀a,‖f a‖≤K)(X:G.Moduli g n (fun _=>0)):
    empiricalStatistic SB g n hs R j f X =
      cuspCoefficient g n * WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f +
      originalAnnularStatistic A X R j f +
      originalNonannularStatistic SB hs X R j f := by
  let Gamma := SB.cofiniteGroup g n hs X
  let nu := surfaceConfigurationLaw Gamma R
  let _ : IsProbabilityMeasure nu := surfaceConfigurationLaw_probability Gamma R
  let _ : IsFiniteMeasure (expectedFactorialMeasure nu j):=surface_real_factorial_finite SB Gamma R hR j
  have hi : Integrable (extendWindowTest f) (expectedFactorialMeasure nu j) :=
    (show MemLp (extendWindowTest f) 2 (expectedFactorialMeasure nu j) from
      MemLp.of_bound (measurable_extendWindowTest f hf).aestronglyMeasurable K
        (ae_of_all _ (extendWindowTest_bound f K hK hb))).integrable (by norm_num)
  have he := integral_bind nu (fun q => orderedFactorialMeasure q j)
    (ExpectedProof.measurable_orderedFactorialMeasure j) (extendWindowTest f) hi
  have hsurf := surface_factorialIntegral SB (primitiveSamplingMeasurability SB)
    Gamma R j (extendWindowTest f) (measurable_extendWindowTest f hf)
  have hthree := actual_three_term_frame_identity (A.model g n X) (hc g n X)
    (SB.regularity g n hs X) (chosenSourceLift (A.model g n X).surface)
    ((W0.typeData g n hs).sourceCusps X).peripheral R hR
    j hj f hf K (fun a => by simpa only [Real.norm_eq_abs] using hb a)
  have hpoint : (∫ fr:FrameBundle Gamma.val,
      ∑ t:OrderedTuple (frameConfiguration Gamma.val R fr).atoms j,
        extendWindowTest f (fun i => (t.val i).val) ∂frameMeasure Gamma.val) =
      (n:ℝ)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre R j f +
      (∑'gamma:SimpleCurve (A.model g n X),
        hyperbolicSignedFibre ((A.model g n X).curves.length gamma.val)
          ((A.model g n X).curves.representative gamma.val).period_pos
          R j (extendWindowTest f)) +
      WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
        (SB.regularity g n hs X) R j (extendWindowTest f) := by
    simpa only [Gamma,SourceBundle.cofiniteGroup,SourceBundle.group,
      extendWindowTest_orderedTuple] using hthree
  change (∫a,extendWindowTest f a ∂expectedFactorialMeasure nu j) = _
  rw [show expectedFactorialMeasure nu j = nu.bind (fun q => orderedFactorialMeasure q j) from rfl,
    he,hsurf,hpoint]
  have hArea : (area Gamma.val univ).toReal = physicalArea g n := by
    change (area (SB.group g n hs X) univ).toReal = physicalArea g n
    rw [SB.actualArea]
    exact ENNReal.toReal_ofReal (physicalArea_pos g n hs).le
  rw [ENNReal.toReal_inv,hArea]
  unfold originalAnnularStatistic originalNonannularStatistic cuspCoefficient
  ring

/-- Zeroth order is the actual empty-tuple unit, at every real radius;
no positive-order annular/nonannular decomposition is used. -/
theorem empiricalStatistic_zero (B:SourceBundle A hc)(g n:ℕ)(hs:WP.Stable g n)
    (R:ℝ)(f:WindowTuple R 0→ℝ)(X:G.Moduli g n (fun _=>0)) :
    empiricalStatistic B g n hs R 0 f X=extendWindowTest f (fun i:Fin 0=>Fin.elim0 i) := by
  let Γ:=B.cofiniteGroup g n hs X
  let ν:=surfaceConfigurationLaw Γ R
  let _ : IsProbabilityMeasure ν:=surfaceConfigurationLaw_probability Γ R
  have he:=@WP.V5.Local.Factorial.ZeroOrder.expectedFactorialMeasure_zero_of_probability
    PSL2 inferInstance ν inferInstance
  change (∫a,extendWindowTest f a∂expectedFactorialMeasure ν 0)=_
  rw [he,integral_dirac]

end WP.V5.Local.RealFactorialConcentration
