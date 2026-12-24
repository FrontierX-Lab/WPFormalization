import Papers.WP.Proof.Local.ActualCompleteKernelMean.ModelBound
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Window
import Papers.WP.Proof.Local.OriginalLeadingPattern.Discrete
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Complete
import Papers.WP.Proof.External.SourceIdentifiedIntrinsicFibre

/-! SAME actual all-repetition Huang filling functional on each original
Block-p root. The ordinary input is exactly the already registered intrinsic
WP regularity/3.25 source, not any global orbital mean or tuple I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.NonsimplePatternMean
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.Stage1.NonsimpleFunctional

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource S M)

/-- The normalized WP integral of the actual primitive FullFilling sum,
with ALL positive repetitions and the original two-orientation convention. -/
def patternAverage {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (f:ℝ→ℝ)(T:ℝ)(y:PositiveLengths (Fintype.card p.Edge)):ℝ:=
 huangCarrierFibre G M h a k st (sourceRootLengths p y).val f T

include W0 S N

/-- ONE intrinsic constant is supplied before all types/patterns/tests.
The actual fixed-WP integrand is absolutely integrable; no Bochner default
value is used as a substitute. All loop slots remain in sourceRootLengths. -/
theorem actual_pattern_regularity :
 ∃K:ℝ,1≤K ∧∀{k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
  (f:ℝ→ℝ)(T B:ℝ),HuangTest f T B→
  Measurable (patternAverage M p h a st f T) ∧
  ∀y:PositiveLengths (Fintype.card p.Edge),
   Integrable (fun X=>huangFillingOrbital
     (M.realize h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property X) f T)
     (G.wpMeasure h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)) ∧
   |patternAverage M p h a st f T y|≤K*(carrierComplexity h a k:ℝ)*(1+T)*Real.exp T*B ∧
   (2*T<∑i,(sourceRootLengths p y).val i→patternAverage M p h a st f T y=0) ∧
   (2*T/Real.pi<(carrierComplexity h a k:ℝ)→patternAverage M p h a st f T y=0):=by
 obtain ⟨K,hK,hreg⟩:=Classical.intrinsic_fibre_source W0 S M N
 refine ⟨K,hK,?_⟩
 intro k p h a st f T B hf
 have hk:1≤k:=WP.V5.OriginalLeadingPattern.pattern_order_pos p
 have he:=hreg h a k st hk f T B hf
 refine ⟨?_,?_⟩
 · exact he.1.comp (measurable_subtype_coe.comp (measurable_sourceRootLengths p))
 · intro y
   exact he.2 (sourceRootLengths p y).val (sourceRootLengths p y).property

/-- Fixed physical-box envelope, linear in the test bound and in the
numerical multiplier bound. This is an actual AH consumer, not tuple I_f. -/
theorem actual_pattern_integral_bound :
 ∃K:ℝ,1≤K ∧∀{k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
  (f:ℝ→ℝ)(T B:ℝ),HuangTest f T B→∀(W:ℝ),0≤W→
  ∀(D:ℝ)(Q:PositiveLengths (Fintype.card p.Edge)→ℝ),0≤D→Measurable Q→
  (∀y∈physicalBox (Fintype.card p.Edge) W,|Q y|≤D)→
  Integrable (fun y=>patternAverage M p h a st f T y*(∏e,y.val e)*Q y)
    (orderedLengthMeasure (Fintype.card p.Edge) W) ∧
  |∫y,patternAverage M p h a st f T y*(∏e,y.val e)*Q y
    ∂orderedLengthMeasure (Fintype.card p.Edge) W|≤
   K*(carrierComplexity h a k:ℝ)*(1+T)*Real.exp T*B*
     W^(Fintype.card p.Edge)*D*(orderedLengthMeasure (Fintype.card p.Edge) W).real univ:=by
 obtain ⟨K,hK,hreg⟩:=actual_pattern_regularity W0 S M N
 refine ⟨K,hK,?_⟩
 intro k p h a st f T B hf W hW D Q hD hQ hBQ
 let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
 let : IsFiniteMeasure mu:=finite_orderedLengthMeasure _ _
 let C:=K*(carrierComplexity h a k:ℝ)*(1+T)*Real.exp T*B
 have hC:0≤C:=by dsimp [C];have hB:=hf.2.1;have hT:=hf.1;positivity
 have hmeas:Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
    patternAverage M p h a st f T y*(∏e,y.val e)*Q y):=by
  exact ((hreg p h a st f T B hf).1.mul (by fun_prop)).mul hQ
 have hb:∀ᵐy∂mu,|patternAverage M p h a st f T y*(∏e,y.val e)*Q y|≤
     C*W^(Fintype.card p.Edge)*D:=by
  have hs:MeasurableSet (physicalBox (Fintype.card p.Edge) W):=by
   simp only [physicalBox,Set.ofPred_forall]
   exact MeasurableSet.iInter (fun e=>measurableSet_le
    ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
  filter_upwards [ae_restrict_mem hs] with y hy
  have hprod:|∏e,y.val e|≤W^(Fintype.card p.Edge):=by
   rw [abs_of_nonneg (Finset.prod_nonneg (fun e _=>(y.property e).le))]
   simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun e _=>(y.property e).le) (fun e _=>hy e)
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul ((hreg p h a st f T B hf).2 y).2.1 hprod
    (abs_nonneg _) (by positivity)) (hBQ y hy) (abs_nonneg _) (by positivity)
 have hi:Integrable (fun y=>patternAverage M p h a st f T y*(∏e,y.val e)*Q y) mu:=by
  apply (integrable_const (C*W^(Fintype.card p.Edge)*D)).mono' hmeas.aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using hb
 refine ⟨hi,?_⟩
 simpa only [Real.norm_eq_abs,C,mu,mul_assoc] using
  (norm_integral_le_of_norm_le_const (μ:=mu)
   (f:=fun y=>patternAverage M p h a st f T y*(∏e,y.val e)*Q y)
   (C:=C*W^(Fintype.card p.Edge)*D) (by simpa only [Real.norm_eq_abs] using hb))

end WP.V5.NonsimplePatternMean
