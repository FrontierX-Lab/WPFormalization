import Papers.WP.Proof.Local.NonsimplePatternMean.Kernel
import Papers.WP.Proof.Local.OriginalLeadingPattern.Density
import Papers.WP.Proof.Local.OriginalPlanarLimit.Coordinates

/-! Actual AH root-volume cancellation and the original planar P/x/K_x
coefficient. No tuple I_f is renamed, and no global carrier count is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.NonsimplePatternMean
open Set WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.RootRegularity WP.V5.GenuineChildCut WP.V5.Spectral WP.V5.OriginalLeadingPattern
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex
open WP.Task2.CoefficientsWindows WP.V5.Stage1.NonsimpleFunctional
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G){k:ℕ}(p:SlotPattern k)

/-- Only the actual SAME root WP volume is cancelled. The zero-mass case
is already covered by rawFibre_eq_volume_mul_average, not division positivity. -/
theorem orbital_root_volume_cancellation (a:ℕ)(st:WP.Stable 0 (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(f:ℝ→ℝ)(T:ℝ):
 patternAverage M p 0 a st f T y*
  rootVolumeProduct P G (skeleton p) {root p} (fun _=>0) (fun _=>a) y.val=
 rawFibre M a k st (sourceRootLengths p y).val f T/(2*Real.pi^2)^WP.dimension 0 (a+k):=by
 rw [source_root_volume_product p 0 a st y.val (fun e=>(y.property e).le),
  rawFibre_eq_volume_mul_average]
 dsimp only [sourceRootLengths,patternAverage]
 ring

theorem actual_orbital_candidate_P_rebase (a:ℕ)(st:WP.Stable 0 (a+k))
 (y:PositiveLengths (Fintype.card p.Edge))(f:ℝ→ℝ)(T:ℝ)
 (v:Fin (Fintype.card (Vertex p)))(hv:v∈leadingCandidates (skeleton p) {root p} (fun _=>0))(lam:ℝ):
 (patternAverage M p 0 a st f T y)*
  fixedAmplitude P G (skeleton p) {root p} (fun _=>0) (fun _=>a) v lam y.val=
 (rawFibre M a k st (sourceRootLengths p y).val f T/
   (2*Real.pi^2)^(a+k-3))*
 ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*
   (2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
 (∏i,WP.boundaryFactor (WP.densityY lam) (physicalLengths (skeleton p) y.val v i)):=by
 have hCover:∀e:Fin (Fintype.card p.Edge),
  (skeleton p).edgeVertex (e,0)∈({root p}:Finset _) ∨
   (skeleton p).edgeVertex (e,1)∈({root p}:Finset _):=by
    intro e
    obtain ⟨b,hb⟩:=skeleton_star p e
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
 have hd:=candidate_root_degree (skeleton p) (skeleton_connected p) {root p}
  (Finset.singleton_nonempty _) (fun _=>0) hCover v hv
 have hdi:((skeleton p).degree v:ℤ)=1:=by
  simp only [Finset.card_singleton] at hd
  exact_mod_cast hd
 have he:Fintype.card p.Edge=k:=by
  rw [source_edge_count]
  simp only [SlotPattern.selfPairs,candidate_pairs_empty p 0 v hv,Finset.card_empty,Nat.sub_zero]
 have hei:(Fintype.card p.Edge:ℤ)=k:=by exact_mod_cast he
 have hc:=orbital_root_volume_cancellation M p a st y f T
 simp only [WP.dimension] at hc
 unfold fixedAmplitude
 rw [Finset.sum_singleton,Finset.prod_singleton,hdi,hei]
 calc
  _=(((WP.XR (WP.densityY lam))^((a:ℤ)-1)*
      (2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
      ((patternAverage M p 0 a st f T y)*
       rootVolumeProduct P G (skeleton p) {root p} (fun _=>0) (fun _=>a) y.val))*
     (∏i,WP.boundaryFactor (WP.densityY lam) (physicalLengths (skeleton p) y.val v i)):=by ring
  _=_:=by rw [hc];ring

variable (hb:∀b∈p.blocks,b.card=1)
include hb in
/-- The SAME actual AH model is exactly the printed planar
P/x/K_x density, in its original labelled physical slots. This formula
keeps the outer 1/k! in the original full source sum. -/
theorem actual_planar_orbital_density (hp:p.pairs=∅)
 (a:ℕ)(st:WP.Stable 0 (a+k))(y:PositiveLengths (Fintype.card p.Edge))
 (lam:ℝ)(hlam:0<lam)(f:ℝ→ℝ)(T:ℝ):
 (patternAverage M p 0 a st f T y)*
 fixedModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) lam y.val=
 (rawFibre M a k st (sourceRootLengths p y).val f T/
   (2*Real.pi^2)^(a+k-3))*
  ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))*
  (∑s:Fin k,WP.boundaryFactor (WP.densityY lam) ((sourceRootLengths p y).val s)*
    ∏i∈Finset.univ.erase s,(planarCapSeries P G ((sourceRootLengths p y).val i) (WP.XR (WP.densityY lam))).re):=by
 let C:ℝ:=(rawFibre M a k st (sourceRootLengths p y).val f T/
   (2*Real.pi^2)^(a+k-3))*
  ((WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ))
 let K:=fun s:Fin k=>(planarCapSeries P G ((sourceRootLengths p y).val s) (WP.XR (WP.densityY lam))).re
 let W:Fin (Fintype.card (Vertex p))→ℝ:=fun v=>
  (patternAverage M p 0 a st f T y)*
  (fixedAmplitude P G (skeleton p) {root p} (fun _=>0) (fun _=>a) v lam y.val*
   capProductValue P G (capVertices {root p} v).card (capDegrees (skeleton p) {root p} v)
    (capLengths (skeleton p) {root p} v y.val) (WP.XR (WP.densityY lam)))

 calc
  _=∑v:Outside p,
    ((patternAverage M p 0 a st f T y)*
     fixedAmplitude P G (skeleton p) {root p} (fun _=>0) (fun _=>a) v.val lam y.val)*
      capProductValue P G (capVertices {root p} v.val).card (capDegrees (skeleton p) {root p} v.val)
       (capLengths (skeleton p) {root p} v.val y.val) (WP.XR (WP.densityY lam)):=by
        rw [original_fixed_model_all_parents p hp hb,Finset.mul_sum]
        have hh:=Finset.sum_coe_sort (Finset.univ.erase (root p)) W
        simpa only [W,mul_assoc] using hh.symm
  _=∑v:Outside p,C*(WP.boundaryFactor (WP.densityY lam)
      ((sourceRootLengths p y).val (outsideSlotEquiv p hb hp v))*
      ∏s∈Finset.univ.erase (outsideSlotEquiv p hb hp v),K s):=by
       apply Finset.sum_congr rfl
       intro v _hv
       have hv:=source_outside_is_candidate p hp hb v.val (Finset.mem_erase.mp v.property).1
       rw [actual_orbital_candidate_P_rebase M p a st y f T v.val hv lam,
         candidate_profile_original_slot p hb hp v y (WP.densityY lam),
         candidate_cap_product_original_slots p hb hp v y lam hlam]
       dsimp only [C,K]
       ring
  _=C*(∑s:Fin k,WP.boundaryFactor (WP.densityY lam) ((sourceRootLengths p y).val s)*
    ∏i∈Finset.univ.erase s,K i):=by
      rw [←Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp (outsideSlotEquiv p hb hp)
       (fun s:Fin k=>WP.boundaryFactor (WP.densityY lam) ((sourceRootLengths p y).val s)*
         ∏i∈Finset.univ.erase s,K i)
  _=_:=rfl



/-- The paper integer normalization equals the actual stable WP dimension. -/
theorem orbital_normalized_fibre (a k:ℕ)(st:WP.Stable 0 (a+k))
 (L:Fin k→ℝ)(f:ℝ→ℝ)(T:ℝ):
 rawFibre M a k st L f T/(2*Real.pi^2)^(a+k-3)=normalizedFibre M a k st L f T:=by
 have hdim:((a+k-3:ℕ):ℤ)=(a:ℤ)+(k:ℤ)-3:=by
  have hh:3≤a+k:=by unfold WP.Stable at st;omega
  omega
 rw [normalizedFibre,←hdim,zpow_neg,zpow_natCast,div_eq_mul_inv,mul_comm]

variable {H:HyperbolicCurveGeometry.{u,v,w} G}{A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (S:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource S M)

include W0 S N in
/-- Actual AH support, not a new cutoff assumption, unboxes the independent
positive-slot integral to the original WHOLE Lebesgue fibre integral. -/
theorem actual_orbital_weight_box_eq_full (a k:ℕ)(st:WP.Stable 0 (a+k))(hk:1≤k)
 (lam:ℝ)(f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (∫L:PositiveLengths k,normalizedFibre M a k st L.val f T*capWeight P G lam L.val
   ∂orderedLengthMeasure k (2*T))=
  ∫L:Fin k→ℝ,normalizedFibre M a k st L f T*capWeight P G lam L:=by
 have hr:=WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W0 S M N
 have he:(∫L:PositiveLengths k,normalizedFibre M a k st L.val f T*capWeight P G lam L.val
    ∂orderedLengthMeasure k (2*T))=
   ∫L:PositiveLengths k,normalizedFibre M a k st L.val f T*capWeight P G lam L.val
    ∂positiveLengthMeasure:=by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro L hL
  have hn:L.val∉Icc (fun _=>0) (fun _=>2*T):=fun hh=>hL hh.2
  rw [normalizedFibre,rawFibre_zero_off_box M hr a k st hk f T B hf L.val hn,mul_zero,zero_mul]
 rw [he,positiveLengthMeasure]
 have hc:=integral_subtype_comap (μ:=volume) (measurableSet_positive_lengths k)
  (fun L:Fin k→ℝ=>normalizedFibre M a k st L f T*capWeight P G lam L)
 refine hc.trans ?_
 apply setIntegral_eq_integral_of_forall_compl_eq_zero
 intro L hL
 rw [normalizedFibre,rawFibre_zero_nonpositive M a k st L f T hL,mul_zero,zero_mul]

include hb W0 S N in
/-- Exact original Omega_ns summand, including its 1/k! and ONE physical
Jacobian, from the SAME AH complete-kernel planar model. -/
theorem actual_planar_model_integral_eq_type (hp:p.pairs=∅)
 (a:ℕ)(st:WP.Stable 0 (a+k))(lam:ℝ)(hlam:0<lam)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 (k.factorial:ℝ)⁻¹*lam*
  (∫y:PositiveLengths (Fintype.card p.Edge),patternAverage M p 0 a st f T y*(∏e,y.val e)*
   fixedModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) lam y.val
   ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))=
 typeFunctional M a k st lam f T:=by
 let C:ℝ:=(WP.XR (WP.densityY lam))^((a:ℤ)-1)*(2*Real.pi^2)^(-(k:ℤ))/(a.factorial:ℝ)
 let J:=fun L:PositiveLengths k=>normalizedFibre M a k st L.val f T*capWeight P G lam L.val
 have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
  patternAverage M p 0 a st f T y*(∏e,y.val e)*
   fixedModel P G (skeleton p) {root p} (fun _=>0) (fun _=>a) lam y.val)=
  (fun y=>C*J (sourceRootLengths p y)):=by
   funext y
   have hd:=actual_planar_orbital_density M p hb hp a st y lam hlam f T
   rw [orbital_normalized_fibre] at hd
   have hj:=WP.V5.PlanarLimit.source_jacobian_slots p hp y
   have hmax:∀i,max ((sourceRootLengths p y).val i) 0=(sourceRootLengths p y).val i:=
    fun i=>max_eq_left ((sourceRootLengths p y).property i).le
   dsimp [C,J,capWeight]
   simp_rw [hmax]
   rw [←hj]
   nlinarith [congrArg (fun z:ℝ=>z*(∏e,y.val e)) hd]
 rw [he,integral_const_mul,WP.V5.PlanarLimit.source_slot_integral p hp]
 have hu:=actual_orbital_weight_box_eq_full M W0 S N a k st (pattern_order_pos p) lam f T B hf
 change _*(_*∫L,J L ∂orderedLengthMeasure k (2*T))=_
 rw [hu]
 unfold typeFunctional
 dsimp only [C]
 rw [zpow_neg,zpow_natCast]
 ring

include hb W0 S N in
/-- Finite-positive-density leading mean for this original actual AH
pattern, with the exact original Omega_ns type contribution. Global
ambient recording and summation over all patterns are separate obligations. -/
theorem actual_planar_pattern_mean (hp:p.pairs=∅)
 (a:ℕ)(st:WP.Stable 0 (a+k))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>(k.factorial:ℝ)⁻¹*
  ((∫y,patternDensity M p 0 a st f T (gs m) (ns m) y
    ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))/(gs m:ℝ))) atTop
  (𝓝 (typeFunctional M a k st lam f T)):=by
 have ht:=(actual_pattern_g_mean_tendsto W0 S M N p 0 a st gs ns hg lam hlam hd f T B (2*T) hf (mul_nonneg (by norm_num) hf.1)).const_mul ((k.factorial:ℝ)⁻¹)
 rw [←mul_assoc,actual_planar_model_integral_eq_type M p hb W0 S N hp a st lam hlam f T B hf] at ht
 exact ht

end WP.V5.NonsimplePatternMean
