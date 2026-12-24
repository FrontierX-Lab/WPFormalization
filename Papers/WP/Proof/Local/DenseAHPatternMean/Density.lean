import Papers.WP.Proof.Local.DenseAHPatternMean.Mean
import Papers.WP.Proof.Local.NonsimplePatternMean.Density
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v w
namespace WP.V5.DenseAHMean
open Set Filter MeasureTheory WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily
open WP.V5.NonsimplePatternMean WP.V5.OriginalLeadingPattern WP.V5.GlobalAllocation
open WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.OrbitalEndpoint
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource S M)
 {k:ℕ}(p:SlotPattern k)

/-- Pointwise identification on the SAME actual AH fibre. The deterministic
λ-family limit identifies the printed critical expression only; the actual
surface dense-kernel limit was proved independently in the parent package. -/
theorem actual_critical_planar_orbital_density (hb:∀b∈p.blocks,b.card=1)(hp:p.pairs=∅)
    (a:ℕ)(st:WP.Stable 0 (a+k))(y:PositiveLengths (Fintype.card p.Edge))(f:ℝ→ℝ)(T:ℝ):
    patternAverage M p 0 a st f T y*(∏e,y.val e)*
      criticalModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) y.val =
    (xCritical^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
      (normalizedFibre M a k st (sourceRootLengths p y).val f T*
        criticalCapWeight P G (sourceRootLengths p y).val) := by
  let W:ℝ:=∑e,y.val e
  have hW:0 ≤ W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
  have hy:y∈physicalBox (Fintype.card p.Edge) W:=by
    intro e
    exact Finset.single_le_sum (fun i _=>(y.property i).le) (Finset.mem_univ e)
  have hLeft:=((actual_pattern_model_infinity_uniform (G:=G) p 0 a st W hW).tendsto_at hy).const_mul
    (patternAverage M p 0 a st f T y*(∏e,y.val e))
  have hX:=parent_tendsto_closed.mono_right nhdsWithin_le_nhds
  have hC:=((hX.zpow₀ ((a:ℤ)-1) (Or.inl WP.Analysis.xCritical_pos_parameter.ne')).mul_const
    ((2*Real.pi^2)^(-(k:ℤ)))).div_const (a.factorial:ℝ)
  have hRight:=hC.mul ((capWeight_tendsto_critical P G (sourceRootLengths p y).val).const_mul
    (normalizedFibre M a k st (sourceRootLengths p y).val f T))
  have hevent:∀ᶠlam:ℝ in atTop,
      patternAverage M p 0 a st f T y*(∏e,y.val e)*
        fixedModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) lam y.val =
      ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
        (normalizedFibre M a k st (sourceRootLengths p y).val f T*
          capWeight P G lam (sourceRootLengths p y).val) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
    have hd:=actual_planar_orbital_density M p hb hp a st y lam hlam f T
    rw [orbital_normalized_fibre] at hd
    have hj:=WP.V5.PlanarLimit.source_jacobian_slots p hp y
    have hmax:∀i,max ((sourceRootLengths p y).val i) 0=(sourceRootLengths p y).val i:=
      fun i=>max_eq_left ((sourceRootLengths p y).property i).le
    dsimp only [capWeight]
    simp_rw [hmax]
    rw [←hj]
    nlinarith [congrArg (fun z:ℝ=>z*(∏e,y.val e)) hd]
  exact tendsto_nhds_unique hLeft (hRight.congr' (hevent.mono (fun _ h=>h.symm)))

include W0 S N in
theorem actual_critical_weight_box_eq_full (a k:ℕ)(st:WP.Stable 0 (a+k))(hk:1 ≤ k)
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    (∫L:PositiveLengths k,normalizedFibre M a k st L.val f T*criticalCapWeight P G L.val
      ∂orderedLengthMeasure k (2*T)) =
    ∫L:Fin k→ℝ,normalizedFibre M a k st L f T*criticalCapWeight P G L := by
  have hr:=WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 S M N
  have he:(∫L:PositiveLengths k,normalizedFibre M a k st L.val f T*criticalCapWeight P G L.val
      ∂orderedLengthMeasure k (2*T))=
      ∫L:PositiveLengths k,normalizedFibre M a k st L.val f T*criticalCapWeight P G L.val
        ∂positiveLengthMeasure := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro L hL
    have hn:L.val∉Icc (fun _=>0) (fun _=>2*T):=fun hh=>hL hh.2
    rw [normalizedFibre,rawFibre_zero_off_box M hr a k st hk f T B hf L.val hn,mul_zero,zero_mul]
  rw [he,positiveLengthMeasure]
  have hc:=integral_subtype_comap (μ:=volume) (measurableSet_positive_lengths k)
    (fun L:Fin k→ℝ=>normalizedFibre M a k st L f T*criticalCapWeight P G L)
  refine hc.trans ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro L hL
  rw [normalizedFibre,rawFibre_zero_nonpositive M a k st L f T hL,mul_zero,zero_mul]

include W0 S N in
/-- Exact source Ω∞ type, with a!, k!, all physical slots, the inverse xc
case a=0 and ONE independent-edge Jacobian retained literally. -/
theorem actual_critical_planar_integral_eq_type (hb:∀b∈p.blocks,b.card=1)(hp:p.pairs=∅)
    (a:ℕ)(st:WP.Stable 0 (a+k))(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
    (k.factorial:ℝ)⁻¹*(∫y:PositiveLengths (Fintype.card p.Edge),
      patternAverage M p 0 a st f T y*(∏e,y.val e)*
        criticalModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) y.val
      ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))=
    criticalTypeFunctional M a k st f T := by
  let C:ℝ:=xCritical^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ)
  let J:=fun L:PositiveLengths k=>normalizedFibre M a k st L.val f T*criticalCapWeight P G L.val
  have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
      patternAverage M p 0 a st f T y*(∏e,y.val e)*
        criticalModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) y.val)=
      (fun y=>C*J (sourceRootLengths p y)) := by
    funext y
    exact actual_critical_planar_orbital_density M p hb hp a st y f T
  rw [he,integral_const_mul,WP.V5.PlanarLimit.source_slot_integral p hp]
  have hu:=actual_critical_weight_box_eq_full W0 S M N a k st (pattern_order_pos p) f T B hf
  change _*(C*∫L,J L ∂orderedLengthMeasure k (2*T))=_
  rw [hu]
  unfold criticalTypeFunctional
  dsimp only [C]
  rw [zpow_neg,zpow_natCast]
  ring

end WP.V5.DenseAHMean
