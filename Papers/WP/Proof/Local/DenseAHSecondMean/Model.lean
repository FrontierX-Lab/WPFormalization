import Papers.WP.Proof.Local.DenseAHSecondMean.Mean
import Papers.WP.Proof.Spectral.PositiveOrbitalDensityEndpoint.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.DenseAHSecond
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean
open WP.V5.OrbitalS2 WP.V5.Local.SphereFamily
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2"=>twoRootSkeleton p (Equiv.refl _)

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Deterministic model-family integral limit, used solely to identify
critical two-root constants. Actual dense convergence is the separate
proved complete-kernel theorem. -/
theorem two_root_model_integral_critical (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0≤W):
 Tendsto (fun lam:ℝ=>∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)) atTop
 (𝓝 (∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W))):=by
 let r:=Fintype.card p.Edge
 let mu:Measure (PositiveLengths r):=positiveLengthMeasure.restrict (physicalBox r W)
 let :IsFiniteMeasure mu:=by
  have he:MeasurableEmbedding (Subtype.val:PositiveLengths r→(Fin r→ℝ)):=
   MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths r)
  refine ⟨?_⟩
  dsimp only [mu]
  rw [Measure.restrict_apply_univ,positiveLengthMeasure,he.comap_apply]
  have hs:Subtype.val '' physicalBox r W⊆Icc (fun _:Fin r=>(0:ℝ)) (fun _=>W):=by
   rintro x ⟨y,hy,rfl⟩
   exact ⟨fun i=>(y.property i).le,hy⟩
  exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top
 have hs:MeasurableSet (physicalBox r W):=by
  simp only [physicalBox,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun e=>measurableSet_le
   ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
 obtain ⟨C,hC,hRoot⟩:=actual_root_weight_envelope M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 T B
 obtain ⟨D,hD,hCritical⟩:=bounded_two_root_critical_kernel (G:=G) p hp g0 g1 a0 a1 st0 st1 gs ns hg hd W hW
 have hUniform:=actual_two_root_model_infinity_uniform (G:=G) p hp g0 g1 a0 a1 st0 st1 W hW
 apply tendsto_integral_filter_of_dominated_convergence (μ:=mu) (fun _=>C*W^r*(D+1))
 · filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
   have hi:=(actual_normalized_mean_uniform M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1
    (fun n=>n) (fun n=>Nat.floor (lam*(n:ℝ))) tendsto_id lam hlam
    (by simpa only [Function.comp_def] using
      (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop) T B W hW).1 f hf
   exact hi.aestronglyMeasurable
 · filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform 1 zero_lt_one] with lam hlam
   filter_upwards [ae_restrict_mem hs] with y hy
   have hK:|fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val|≤D+1:=by
    have hh:|criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val-
      fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val|≤1:=by
     simpa only [Real.dist_eq] using (hlam y hy).le
    rw [abs_sub_comm] at hh
    have hcrit:=hCritical y hy
    linarith [abs_sub_abs_le_abs_sub
     (fixedModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) lam y.val)
     (criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val)]
   have hJ:|∏e,y.val e|≤W^r:=by
    rw [abs_of_nonneg (Finset.prod_nonneg (fun e _=>(y.property e).le))]
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
     Finset.prod_le_prod₀ (s:=Finset.univ) (fun e _=>(y.property e).le) (fun e _=>hy e)
   simp only [Real.norm_eq_abs,abs_mul]
   exact mul_le_mul (mul_le_mul ((hRoot f hf).2 y) hJ (abs_nonneg _) hC) hK
    (abs_nonneg _) (mul_nonneg hC (pow_nonneg hW _))
 · exact integrable_const _
 · filter_upwards [ae_restrict_mem hs] with y hy
   exact (hUniform.tendsto_at hy).const_mul
    (actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e))

/-- Positive selected genus kills the actual critical two-root kernel,
by the proved deterministic candidate classification. -/
theorem two_root_critical_nonplanar_zero (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (hn:g0≠0∨g1≠0)(y:PositiveLengths (Fintype.card p.Edge)):
 criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val=0:=by
 let W:=∑e,y.val e
 have hW:0≤W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
 have hy:y∈physicalBox (Fintype.card p.Edge) W:=fun e=>
  Finset.single_le_sum (fun j _=>(y.property j).le) (Finset.mem_univ e)
 have ht:=(actual_two_root_model_infinity_uniform (G:=G) p hp g0 g1 a0 a1 st0 st1 W hW).tendsto_at hy
 simp_rw [actual_nonplanar_model_zero (G:=G) p g0 g1 a0 a1 hn] at ht
 exact tendsto_nhds_unique ht tendsto_const_nhds

end WP.V5.DenseAHSecond
