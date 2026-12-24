import Papers.WP.Proof.Local.AnnularSecondMoment.Source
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
namespace WP.V5.Local.FactorialConcentration
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.SpatialInversion
open WP.V5.Local.SamplingFamily WP.V5.Stage1.PositiveTupleSplit
open WP.V5.Local.ParabolicMean WP.V5.Local.AnnularVariance WP.V5.FiniteMean
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CyclicModels
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- The literal original nonannular physical-area statistic. This definition
contains no mean, variance, or asserted concentration property. -/
def originalNonannularStatistic (SB:SourceBundle A hc)
    {g n:ℕ}(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(j:ℕ)(f:WindowTuple R j→ℝ):ℝ :=
  WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
    (SB.regularity g n hs X) R j (extendWindowTest f) / physicalArea g n

/-- On each SAME actual source surface, the empirical conditional factorial
statistic equals its three original components. The parabolic term is constant
on moduli. Inverse primitive orientations are already inside the cyclic U. -/
theorem actual_conditional_factorial_three_term (SB:SourceBundle A hc)
    (W0:ClassicalWPSource SB)(g n:ℕ)(hs:WP.Stable g n)
    (N j:ℕ)(hj:0<j)(f:WindowTuple (N:ℝ) j→ℝ)(hf:Measurable f)
    (K:ℝ)(hK:0≤K)(hb:∀a,‖f a‖≤K)(X:G.Moduli g n (fun _=>0)):
    conditionalFactorialStatistic SB g n hs N j f X =
      cuspCoefficient g n * WP.V5.Stage1.AnnularBound.parabolicWindowFibre (N:ℝ) j f +
      originalAnnularStatistic A X (N:ℝ) j f +
      originalNonannularStatistic SB hs X (N:ℝ) j f := by
  let Gamma := SB.cofiniteGroup g n hs X
  let nu := surfaceConfigurationLaw Gamma (N:ℝ)
  let _ : IsProbabilityMeasure nu := surfaceConfigurationLaw_probability Gamma (N:ℝ)
  obtain ⟨M,hM⟩ := WP.V5.Local.FactorialGroup.exists_common_actual_primitive_cap N
  let _ : IsFiniteMeasure (expectedFactorialMeasure nu j) :=
    ExpectedProof.expectedFactorialMeasure_finite nu M (surfaceConfigurationLaw_cap Gamma N M hM) j
  have hi : Integrable (extendWindowTest f) (expectedFactorialMeasure nu j) :=
    (show MemLp (extendWindowTest f) 2 (expectedFactorialMeasure nu j) from
      MemLp.of_bound (measurable_extendWindowTest f hf).aestronglyMeasurable K
        (ae_of_all _ (extendWindowTest_bound f K hK hb))).integrable (by norm_num)
  have he := integral_bind nu (fun q => orderedFactorialMeasure q j)
    (ExpectedProof.measurable_orderedFactorialMeasure j) (extendWindowTest f) hi
  have hsurf := surface_factorialIntegral SB (primitiveSamplingMeasurability SB)
    Gamma (N:ℝ) j (extendWindowTest f) (measurable_extendWindowTest f hf)
  have hthree := actual_three_term_frame_identity (A.model g n X) (hc g n X)
    (SB.regularity g n hs X) (chosenSourceLift (A.model g n X).surface)
    ((W0.typeData g n hs).sourceCusps X).peripheral (N:ℝ) (Nat.cast_nonneg N)
    j hj f hf K (fun a => by simpa only [Real.norm_eq_abs] using hb a)
  have hpoint : (∫ fr:FrameBundle Gamma.val,
      ∑ t:OrderedTuple (frameConfiguration Gamma.val (N:ℝ) fr).atoms j,
        extendWindowTest f (fun i => (t.val i).val) ∂frameMeasure Gamma.val) =
      (n:ℝ)*WP.V5.Stage1.AnnularBound.parabolicWindowFibre (N:ℝ) j f +
      (∑'gamma:SimpleCurve (A.model g n X),
        hyperbolicSignedFibre ((A.model g n X).curves.length gamma.val)
          ((A.model g n X).curves.representative gamma.val).period_pos
          (N:ℝ) j (extendWindowTest f)) +
      WP.V5.OuterSigned.sourceSigned (A.model g n X) (hc g n X)
        (SB.regularity g n hs X) (N:ℝ) j (extendWindowTest f) := by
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

/-- At order zero the original conditional statistic is one constant test
value. No positive-order geometric decomposition is used. -/
theorem actual_conditional_factorial_zero (SB:SourceBundle A hc)
    (g n:ℕ)(hs:WP.Stable g n)(N:ℕ)(f:WindowTuple (N:ℝ) 0→ℝ)
    (X:G.Moduli g n (fun _=>0)):
    conditionalFactorialStatistic SB g n hs N 0 f X=
      extendWindowTest f (fun i:Fin 0=>Fin.elim0 i) := by
  let Gamma := SB.cofiniteGroup g n hs X
  let nu := surfaceConfigurationLaw Gamma (N:ℝ)
  have hnu : IsProbabilityMeasure nu := surfaceConfigurationLaw_probability Gamma (N:ℝ)
  have he := @WP.V5.Local.Factorial.ZeroOrder.expectedFactorialMeasure_zero_of_probability
    PSL2 inferInstance nu hnu
  change (∫a,extendWindowTest f a ∂expectedFactorialMeasure nu 0)=_
  rw [he,integral_dirac]

/-- Consequently the literal order-zero empirical factorial statistic has
identically zero centered square, for every stable original WP probability. -/
theorem actual_conditional_factorial_zero_centered (SB:SourceBundle A hc)
    (g n:ℕ)(hs:WP.Stable g n)(N:ℕ)(f:WindowTuple (N:ℝ) 0→ℝ):
    (∫X:G.Moduli g n (fun _=>0),
      (conditionalFactorialStatistic SB g n hs N 0 f X-
        ∫Z:G.Moduli g n (fun _=>0),conditionalFactorialStatistic SB g n hs N 0 f Z
          ∂wpProbability G g n)^2 ∂wpProbability G g n)=0 := by
  let _ := source_wp_probability (G:=G) g n hs
  simp only [actual_conditional_factorial_zero,integral_const,measureReal_def,
    measure_univ,ENNReal.toReal_one,one_smul,sub_self,zero_pow (by norm_num : (2:ℕ)≠0)]

end WP.V5.Local.FactorialConcentration
