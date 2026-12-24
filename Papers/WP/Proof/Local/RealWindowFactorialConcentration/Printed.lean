import Papers.WP.Proof.Local.RealWindowFactorialConcentration.Centered
import Papers.WP.Proof.Local.SourceMeanScaling.Mean

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.RealFactorialConcentration
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Factorial
open WP.V5.Local.Factorial.InversionProof WP.V5.Local.SpatialInversion
open WP.V5.Local.ParabolicMean WP.V5.FiniteMean WP.V5.RawFibre WP.V5.Local.SamplingFamily
open WP.V5.Local.BorderedWP WP.V5.ActualCutFibres WP.V5.ActualSignedFibre

/-- Ordinary probability centering: both actual variance and the actual
first mean are used. No mixed covariance or pointwise convergence is assumed. -/
theorem square_to_limit_of_centered
    {α:ℕ→Type u}[∀m,MeasurableSpace (α m)](μ:∀m,Measure (α m))
    [∀m,IsProbabilityMeasure (μ m)](U:∀m,α m→ℝ)(l:ℝ)
    (hU:∀m,MemLp (U m) 2 (μ m))
    (hVar:Tendsto (fun m=>∫x,(U m x-∫y,U m y∂μ m)^2∂μ m) atTop (𝓝 (0:ℝ)))
    (hMean:Tendsto (fun m=>∫x,U m x∂μ m) atTop (𝓝 l)):
    Tendsto (fun m=>∫x,(U m x-l)^2∂μ m) atTop (𝓝 (0:ℝ)) := by
  have hBias:Tendsto (fun m=>(∫x,U m x∂μ m-l)^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0)] using
      (hMean.sub (tendsto_const_nhds : Tendsto (fun _:ℕ=>l) atTop (𝓝 l))).pow 2
  have hBound:Tendsto (fun m=>2*(∫x,(U m x-∫y,U m y∂μ m)^2∂μ m)+
      2*(∫x,U m x∂μ m-l)^2) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,zero_add] using (hVar.const_mul 2).add (hBias.const_mul 2)
  apply squeeze_zero' (Eventually.of_forall fun _=>integral_nonneg fun _=>sq_nonneg _) ?_ hBound
  exact Eventually.of_forall fun m=>by
    have hc:MemLp (fun x=>U m x-∫y,U m y∂μ m) 2 (μ m):=
      (hU m).sub (memLp_const _)
    have he:MemLp (fun x=>U m x-l) 2 (μ m):=(hU m).sub (memLp_const _)
    calc
      _≤∫x,2*(U m x-∫y,U m y∂μ m)^2+2*(∫y,U m y∂μ m-l)^2∂μ m := by
        apply integral_mono he.integrable_sq
          ((hc.integrable_sq.const_mul 2).add (integrable_const _))
        intro x
        change (U m x-l)^2≤2*(U m x-∫y,U m y∂μ m)^2+2*(∫y,U m y∂μ m-l)^2
        nlinarith [sq_nonneg ((U m x-∫y,U m y∂μ m)-(∫y,U m y∂μ m-l))]
      _=_:=by
        rw [integral_add (hc.integrable_sq.const_mul 2) (integrable_const _),
          integral_const_mul,integral_const]
        simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{0,v} P}
 {H:HyperbolicCurveGeometry.{0,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}

/-- Actual WP expectation, the SAME area-rooted factorial measure, and the
literal original prelimit window integral agree at every stable source. -/
theorem mean_empirical_eq_prelimit (SB:SourceBundle A hc)(W0:ClassicalWPSource SB)
    (g n:ℕ)(hs:WP.Stable g n)(R:ℝ)(hR:0≤R)(j:ℕ)
    (f:WindowTuple R j→ℝ)(hf:Measurable f)(K:ℝ)(hK:0≤K)(hb:∀a,‖f a‖≤K):
    (∫X:G.Moduli g n (fun _=>0),empiricalStatistic SB g n hs R j f X∂wpProbability G g n)=
      prelimitWindowIntegral SB g n hs R j f := by
  unfold prelimitWindowIntegral
  rw [prelimit_factorial_identity SB W0 (primitiveSamplingMeasurability SB)
    g n hs R hR (actual_wp_mass_nonzero g n hs) j (extendWindowTest f)
    (measurable_extendWindowTest f hf) K (extendWindowTest_bound f K hK hb)]
  apply integral_congr_ae
  exact ae_of_all _ fun X=>by
    let Γ:=SB.cofiniteGroup g n hs X
    let ν:=surfaceConfigurationLaw Γ R
    let _ : IsProbabilityMeasure ν:=surfaceConfigurationLaw_probability Γ R
    let _ : IsFiniteMeasure (expectedFactorialMeasure ν j):=surface_real_factorial_finite SB Γ R hR j
    have hi:Integrable (extendWindowTest f) (expectedFactorialMeasure ν j):=
      (show MemLp (extendWindowTest f) 2 (expectedFactorialMeasure ν j) from
        MemLp.of_bound (measurable_extendWindowTest f hf).aestronglyMeasurable K
          (ae_of_all _ (extendWindowTest_bound f K hK hb))).integrable (by norm_num)
    have he:=integral_bind ν (fun q=>orderedFactorialMeasure q j)
      (ExpectedProof.measurable_orderedFactorialMeasure j) (extendWindowTest f) hi
    change (∫a,extendWindowTest f a∂expectedFactorialMeasure ν j)=_
    rw [show expectedFactorialMeasure ν j=ν.bind (fun q=>orderedFactorialMeasure q j) from rfl,he]
    exact surface_factorialIntegral SB (primitiveSamplingMeasurability SB) Γ R j
      (extendWindowTest f) (measurable_extendWindowTest f hf)

variable (SB:SourceBundle A hc)(W0:ClassicalWPSource SB)(Slices:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
  (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
  (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
  F g n st L hL R hR j hj f
   ((Slices.typeSource g n st).toOriginal L hL (toModuli rho))=
    signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
      R j (extendWindowTest f.val))

include hF in
/-- The supplied normal actual-source identity determines the SAME printed
functional; its first-mean theorem is proved, not an incoming limit field. -/
theorem actual_real_mean_tendsto_printed
    (T:MulticurveTopology.{0,v,w,z} G H)(MI:MirzakhaniIntegration G H T)
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      empiricalStatistic SB (gs m) (ns m) (hs m) R j f.val X∂wpProbability G (gs m) (ns m))
      atTop (𝓝 (WP.V5.RootLength.fullPrintedLimitFunctional F lam R hR j hj f)) := by
  obtain ⟨F0,hF0,hMean⟩:=WP.V5.MeanScale.exists_actual_full_printed_mean_bounded_model.{v,w,z} W0 Slices
  have heF:F=F0:=family_ext W0 Slices F F0 hF hF0
  subst F0
  obtain ⟨K,hK,hb⟩:=f.property.2
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  obtain ⟨N,hN⟩:=hMean T MI gs ns hs hg lam hlam hd R hR j hj K hK
    (eps/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with m hm
  rw [mean_empirical_eq_prelimit SB W0 (gs m) (ns m) (hs m) R hR j f.val f.property.1
    K hK (fun a=>by simpa only [Real.norm_eq_abs] using hb a),Real.dist_eq]
  exact (hN m hm f hb).trans_lt (by linarith)

include hF in
/-- Actual ALL-real-radius empirical factorial L2 convergence to the full
printed alpha, arbitrary bounded signed Borel tests and finite positive density. -/
theorem actual_real_printed_l2
    (T:MulticurveTopology.{0,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
    (MI:MirzakhaniIntegration G H T)
    (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m))(hg:Tendsto gs atTop atTop)
    (lam:ℝ)(hlam:0<lam)(hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j):
    (∀m,MemLp (empiricalStatistic SB (gs m) (ns m) (hs m) R j f.val)
      2 (wpProbability G (gs m) (ns m))) ∧
    Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
      (empiricalStatistic SB (gs m) (ns m) (hs m) R j f.val X-
        WP.V5.RootLength.fullPrintedLimitFunctional F lam R hR j hj f)^2
      ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨K,hK,hb⟩:=f.property.2
  obtain ⟨hMem,hVar⟩:=actual_real_centered_l2 A T AC SB W0 MI Slices
    gs ns hs hg lam hlam hd R hR j hj f.val f.property.1 K hK
    (fun a=>by simpa only [Real.norm_eq_abs] using hb a)
  refine ⟨hMem,?_⟩
  let (m:ℕ):IsProbabilityMeasure (wpProbability G (gs m) (ns m)):=
    source_wp_probability (G:=G) (gs m) (ns m) (hs m)
  exact square_to_limit_of_centered _ _ _ hMem hVar
    (actual_real_mean_tendsto_printed SB W0 Slices F hF T MI
      gs ns hs hg lam hlam hd R hR j hj f)

/-- Order zero at every real radius is exactly the original empty-tuple
unit. Its square error is identically zero, with no density hypothesis. -/
theorem actual_real_zero_squared_error (g n:ℕ)(hs:WP.Stable g n)(R:ℝ)
    (f:WindowTuple R 0→ℝ):
    (∫X:G.Moduli g n (fun _=>0),
      (empiricalStatistic SB g n hs R 0 f X-
        extendWindowTest f (fun i:Fin 0=>Fin.elim0 i))^2∂wpProbability G g n)=0 := by
  simp only [empiricalStatistic_zero,sub_self,zero_pow (by norm_num : (2:ℕ)≠0),integral_zero]


include W0 Slices in
/-- ONE actual source family before ALL stable sequences, real windows,
positive orders and arbitrary bounded signed tests. No mean, variance,
law or chosen source-family identity is an incoming assumption. -/
theorem exists_actual_real_printed_factorial_l2_model:
 ∃F:FibreFamily G,
 (∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((Slices.typeSource a b st).toOriginal L hL (toModuli rho))=
     signedFibre (representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
       R j (extendWindowTest f.val)) ∧
 ∀(T:MulticurveTopology.{0,v,w,z} G H)(_AC:AmbientCurveCompatibility A T)
   (_MI:MirzakhaniIntegration G H T)
   (gs ns:ℕ→ℕ)(hs:∀m,WP.Stable (gs m) (ns m)),Tendsto gs atTop atTop→
 ∀lam:ℝ,0<lam→Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)→
 ∀(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j),
   (∀m,MemLp (empiricalStatistic SB (gs m) (ns m) (hs m) R j f.val)
     2 (wpProbability G (gs m) (ns m))) ∧
   Tendsto (fun m=>∫X:G.Moduli (gs m) (ns m) (fun _=>0),
     (empiricalStatistic SB (gs m) (ns m) (hs m) R j f.val X-
       WP.V5.RootLength.fullPrintedLimitFunctional F lam R hR j hj f)^2
     ∂wpProbability G (gs m) (ns m)) atTop (𝓝 (0:ℝ)) := by
  obtain ⟨F,hRep,_⟩:=WP.V5.MeanScale.exists_actual_full_printed_mean_bounded_model.{v,w,z} W0 Slices
  refine ⟨F,hRep,?_⟩
  intro T AC MI gs ns hs hg lam hlam hd R hR j hj f
  exact actual_real_printed_l2 SB W0 Slices F hRep T AC MI
    gs ns hs hg lam hlam hd R hR j hj f


/-- Zeroth order has no random fluctuation or covariance with any other
actual source statistic. This is a constant identity, not a positive-order
annular theorem. -/
theorem actual_real_zero_variance_covariance (g n:ℕ)(hs:WP.Stable g n)(R:ℝ)
    (f:WindowTuple R 0→ℝ)(Y:G.Moduli g n (fun _=>0)→ℝ):
    ProbabilityTheory.variance (empiricalStatistic SB g n hs R 0 f) (wpProbability G g n)=0 ∧
    ProbabilityTheory.covariance (empiricalStatistic SB g n hs R 0 f) Y (wpProbability G g n)=0 ∧
    ProbabilityTheory.covariance Y (empiricalStatistic SB g n hs R 0 f) (wpProbability G g n)=0 := by
  have he:empiricalStatistic SB g n hs R 0 f=
      fun _=>extendWindowTest f (fun i:Fin 0=>Fin.elim0 i):=
    funext (empiricalStatistic_zero SB g n hs R f)
  rw [he]
  let _ := source_wp_probability (G:=G) g n hs
  constructor
  · simp [ProbabilityTheory.variance,ProbabilityTheory.evariance]
  · exact ⟨ProbabilityTheory.covariance_const_left _,ProbabilityTheory.covariance_const_right _⟩

/-- The original prelimit zeroth factorial measure is the same empty-tuple
unit at every real window, before taking any asymptotic regime. -/
theorem actual_real_zero_prelimit (g n:ℕ)(hs:WP.Stable g n)(R:ℝ)
    (f:WindowTuple R 0→ℝ):
    prelimitWindowIntegral SB g n hs R 0 f=
      extendWindowTest f (fun i:Fin 0=>Fin.elim0 i) := by
  unfold prelimitWindowIntegral
  rw [WP.V5.Local.TupleIntegral.ZeroOrder.source_prelimit_factorial_zero SB g n hs R
    (actual_wp_mass_nonzero g n hs),integral_dirac]

end WP.V5.Local.RealFactorialConcentration
