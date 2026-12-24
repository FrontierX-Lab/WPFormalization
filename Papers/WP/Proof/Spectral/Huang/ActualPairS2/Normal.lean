import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Finite
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Borel
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Bound

/-! Source-facing S2 analysis on the literal restricted positive Lebesgue
measure. No inherited measure abbreviation is replaced by a new definition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2"=>twoRootSkeleton p (Equiv.refl _)

def rootProfile (z0 z1:ℕ)(i:Fin (Fintype.card (Vertex p)+1)):ℕ:=
 if i=selectedRoots p 0 then z0 else if i=selectedRoots p 1 then z1 else 0

@[simp] theorem rootProfile_first (z0 z1:ℕ):rootProfile p z0 z1 (selectedRoots p 0)=z0:=by
 simp only [rootProfile,ite_true]
@[simp] theorem rootProfile_second (z0 z1:ℕ):rootProfile p z0 z1 (selectedRoots p 1)=z1:=by
 have hn:selectedRoots p 1≠selectedRoots p 0:=by
  intro he;exact (by decide:(1:Fin 2)≠0) ((selectedRoots_injective p) he)
 simp only [rootProfile,hn,ite_false,ite_true]

theorem root_profile_stable (g0 g1 a0 a1:ℕ)
 (st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2)):
 ∀i∈roots p,Stable (rootProfile p g0 g1 i) ((S2).degree i+rootProfile p a0 a1 i):=by
 intro i hi
 simp only [roots,Finset.mem_insert,Finset.mem_singleton] at hi
 rcases hi with rfl|rfl
 · simpa only [rootProfile_first,first_root_degree,Nat.add_comm] using st0
 · simpa only [rootProfile_second,second_root_degree,Nat.add_comm] using st1

def actualRootWeight (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (f:ℝ→ℝ)(T:ℝ)(y:PositiveLengths (Fintype.card p.Edge)):ℝ:=
 huangCarrierFibre G M g0 a0 k1 st0 (firstSourceLengths p y).val f T*
 huangCarrierFibre G M g1 a1 k2 st1 (secondSourceLengths p y).val f T

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- ONE constant precedes ALL original Huang tests with the fixed T/B.
Both actual root WP averages and the complete shared-edge vectors are used. -/
theorem actual_root_weight_envelope
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (T B:ℝ):∃C:ℝ,0≤C ∧∀f:ℝ→ℝ,HuangTest f T B→
 Measurable (actualRootWeight M p g0 g1 a0 a1 st0 st1 f T) ∧
 ∀y,|actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y|≤C:=by
 obtain ⟨K,hK,hr⟩:=Classical.intrinsic_fibre_source W0 Slices M N
 let b0:=K*(carrierComplexity g0 a0 k1:ℝ)*(1+max T 0)*Real.exp T*(max B 0)
 let b1:=K*(carrierComplexity g1 a1 k2:ℝ)*(1+max T 0)*Real.exp T*(max B 0)
 refine ⟨b0*b1,mul_nonneg (by dsimp [b0];positivity) (by dsimp [b1];positivity),?_⟩
 intro f hf
 have h0:=hr g0 a0 k1 st0 hk0 f T B hf
 have h1:=hr g1 a1 k2 st1 hk1 f T B hf
 refine ⟨(h0.1.comp (measurable_subtype_coe.comp (measurable_first_source p))).mul
  (h1.1.comp (measurable_subtype_coe.comp (measurable_second_source p))),?_⟩
 intro y
 have hb0:|huangCarrierFibre G M g0 a0 k1 st0 (firstSourceLengths p y).val f T|≤b0:=by
  simpa only [b0,max_eq_left hf.1,max_eq_left hf.2.1] using
   (h0.2 (firstSourceLengths p y).val (firstSourceLengths p y).property).2.1
 have hb1:|huangCarrierFibre G M g1 a1 k2 st1 (secondSourceLengths p y).val f T|≤b1:=by
  simpa only [b1,max_eq_left hf.1,max_eq_left hf.2.1] using
   (h1.2 (secondSourceLengths p y).val (secondSourceLengths p y).property).2.1
 rw [actualRootWeight,abs_mul]
 exact mul_le_mul hb0 hb1 (abs_nonneg _) (by dsimp [b0];positivity)

include W0 Slices N in
/-- Actual absolute L1 and its test-uniform local bound on the literal
original independent-edge measure, for every bounded Borel multiplier. -/
theorem actual_weighted_integral_bound
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (T B W:ℝ)(hW:0≤W):∃C:ℝ,0≤C ∧∀f:ℝ→ℝ,HuangTest f T B→
 ∀(D:ℝ)(Q:PositiveLengths (Fintype.card p.Edge)→ℝ),0≤D→Measurable Q→
 (∀y∈physicalBox (Fintype.card p.Edge) W,|Q y|≤D)→
 let mu:=positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
 Integrable (fun y=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Q y) mu ∧
 |∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Q y ∂mu|≤
 C*D:=by
 obtain ⟨C,hC,hr⟩:=actual_root_weight_envelope M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 T B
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
 refine ⟨C*W^r*mu.real univ,by positivity,?_⟩
 intro f hf D Q hD hQ hBQ
 have hs:MeasurableSet (physicalBox r W):=by
  simp only [physicalBox,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun e=>measurableSet_le
   ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
 have hm:Measurable (fun y:PositiveLengths r=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Q y):=
  ((hr f hf).1.mul (by fun_prop)).mul hQ
 have hb:∀ᵐy∂mu,|actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Q y|≤C*W^r*D:=by
  filter_upwards [ae_restrict_mem hs] with y hy
  have hj:|∏e,y.val e|≤W^r:=by
   rw [abs_of_nonneg (Finset.prod_nonneg (fun e _=>(y.property e).le))]
   simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Finset.prod_le_prod₀ (s:=Finset.univ) (fun e _=>(y.property e).le) (fun e _=>hy e)
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul ((hr f hf).2 y) hj (abs_nonneg _) hC) (hBQ y hy)
   (abs_nonneg _) (mul_nonneg hC (pow_nonneg hW _))
 have hi:Integrable (fun y:PositiveLengths r=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Q y) mu:=
  (integrable_const _).mono' hm.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hb)
 refine ⟨hi,?_⟩
 have h:=norm_integral_le_of_norm_le_const (μ:=mu)
  (f:=fun y:PositiveLengths r=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Q y)
  (C:=C*W^r*D) (by simpa only [Real.norm_eq_abs] using hb)
 simpa only [Real.norm_eq_abs,mul_assoc,mul_comm D,mul_left_comm D] using h

end WP.V5.OrbitalS2
