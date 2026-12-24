import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Support

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal
namespace WP.V5.OrbitalS2
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)

def planarProfileLimit (a0 k1 a1 k2:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (lam:ℝ)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*lam^2*
 ∑p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
  ∫y,actualRootWeight M p.val 0 0 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
    (rootProfile p.val 0 0) (rootProfile p.val a0 a1) lam y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T))

def planarProfileMean (a0 k1 a1 k2:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (f:ℝ→ℝ)(T:ℝ)(g n:ℕ):ℝ:=
 (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
 ∑p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
  (∫y,actualDensity M p.val 0 0 a0 a1 st0 st1 f T g n y ∂positiveLengthMeasure)/(g:ℝ)^2

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- Complete connected-pattern finite assembly of the actual planar-root
kernel limit. No limiting value or desired variance is assumed. -/
theorem planar_profile_mean_tendsto (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>planarProfileMean M a0 k1 a1 k2 st0 st1 f T (gs m) (ns m)) atTop
 (𝓝 (planarProfileLimit M a0 k1 a1 k2 st0 st1 lam f T)):=by
 have he:∀p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
  Tendsto (fun m=>(∫y,actualDensity M p.val 0 0 a0 a1 st0 st1 f T (gs m) (ns m) y
   ∂positiveLengthMeasure)/(gs m:ℝ)^2) atTop
  (𝓝 (lam^2*∫y,actualRootWeight M p.val 0 0 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
    (rootProfile p.val 0 0) (rootProfile p.val a0 a1) lam y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)))):=by
  intro p
  have ht:=actual_full_second_mean_tendsto M p.val W0 Slices N p.property
   0 0 a0 a1 st0 st1 hk0 hk1 gs ns hg lam hlam hd f T B hf
  rw [←actual_model_box_eq_full M p.val W0 Slices N 0 0 a0 a1 st0 st1 hk0 hk1 f T B hf lam] at ht
  exact ht
 have ht:=(tendsto_finsetSum Finset.univ (fun p _=>he p)).const_mul
  (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)
 simpa only [planarProfileMean,planarProfileLimit,←Finset.mul_sum,mul_assoc] using ht

include W0 Slices N in
/-- Exact nonnegative Bochner/NN identification, retaining both factorials
and ONE physical Jacobian. This uses actual L1, not pointwise finiteness. -/
theorem planar_profile_limit_ofReal (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 ENNReal.ofReal (planarProfileLimit M a0 k1 a1 k2 st0 st1 lam f T)=
 actualModelType M a0 k1 a1 k2 st0 st1 lam f T (2*T):=by
 let fact:ℝ:=((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹
 have hfact:0≤fact:=by dsimp [fact];positivity
 let F:=fun(p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})
  (y:PositiveLengths (Fintype.card p.val.Edge))=>
  actualRootWeight M p.val 0 0 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
    (rootProfile p.val 0 0) (rootProfile p.val a0 a1) lam y.val
 have hi(p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected}):Integrable (F p) (positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T))):=
  (actual_normalized_mean_uniform M p.val W0 Slices N p.property 0 0 a0 a1 st0 st1 hk0 hk1
   gs ns hg lam hlam hd T B (2*T) (mul_nonneg (by norm_num) hf.1)).1 f hf
 have hav0(p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})(y:PositiveLengths (Fintype.card p.val.Edge)):
  0≤huangCarrierFibre G M 0 a0 k1 st0 (firstSourceLengths p.val y).val f T:=by
  rw [actual_average_raw_ratio]
  exact div_nonneg (actual_raw_nonneg M a0 k1 st0 _ f T hpos) ENNReal.toReal_nonneg
 have hav1(p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})(y:PositiveLengths (Fintype.card p.val.Edge)):
  0≤huangCarrierFibre G M 0 a1 k2 st1 (secondSourceLengths p.val y).val f T:=by
  rw [actual_average_raw_ratio]
  exact div_nonneg (actual_raw_nonneg M a1 k2 st1 _ f T hpos) ENNReal.toReal_nonneg
 have hn(p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected})(y:PositiveLengths (Fintype.card p.val.Edge)):0≤F p y:=by
  exact mul_nonneg (mul_nonneg (mul_nonneg (hav0 p y) (hav1 p y))
   (Finset.prod_nonneg (fun e _=>(y.property e).le)))
   (actual_fixed_model_nonneg (G:=G) p.val p.property 0 0 a0 a1 st0 st1 gs ns hg lam hlam hd y)
 have he(p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected}):ENNReal.ofReal (fact*lam^2*∫y,F p y
    ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)))=
  ENNReal.ofReal lam^2*∫⁻y,actualModelDensity M p a0 a1 st0 st1 lam f T y
    ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)):=by
  have hb:(fun y=>fact*F p y)=fun y:PositiveLengths (Fintype.card p.val.Edge)=>
    fact*actualRootWeight M p.val 0 0 a0 a1 st0 st1 f T y*(∏e,y.val e)*
    fixedModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
     (rootProfile p.val 0 0) (rootProfile p.val a0 a1) lam y.val:=by funext y;dsimp [F];ring
  have hj:(∫y,fact*F p y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)))=
   fact*∫y,F p y ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)):=integral_const_mul _ _
  calc
   _=ENNReal.ofReal (lam^2)*ENNReal.ofReal (∫y,fact*F p y
     ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T))):=by
    rw [hj,←ENNReal.ofReal_mul (sq_nonneg lam)]
    congr 1
    ring
   _=ENNReal.ofReal lam^2*∫⁻y,ENNReal.ofReal (fact*F p y)
     ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)):=by
    rw [ENNReal.ofReal_pow hlam.le,ofReal_integral_eq_lintegral_ofReal ((hi p).const_mul fact)
     (Eventually.of_forall (fun y=>mul_nonneg hfact (hn p y)))]
   _=_:=by
    congr 1
    apply lintegral_congr
    intro y
    have hz:rootProfile p.val 0 0=(fun _=>0):=by funext i;simp [rootProfile]
    have hmod:=actual_fixed_model_nonneg (G:=G) p.val p.property 0 0 a0 a1 st0 st1 gs ns hg lam hlam hd y
    rw [hz] at hmod
    dsimp only [F,actualRootWeight,actualModelDensity]
    rw [hz,ENNReal.ofReal_mul hfact,ENNReal.ofReal_mul' hmod]
    rw [ENNReal.ofReal_mul' (Finset.prod_nonneg (fun e _=>(y.property e).le)),
     ENNReal.ofReal_mul (hav0 p y),ENNReal.ofReal_prod_of_nonneg (fun e _=>(y.property e).le)]
    ac_rfl
 unfold planarProfileLimit actualModelType
 change ENNReal.ofReal (fact*lam^2*∑p,∫y,F p y
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)))=_
 rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun p _=>
  mul_nonneg (mul_nonneg hfact (sq_nonneg lam)) (integral_nonneg (hn p)))]
 simp_rw [he]
 rw [Finset.mul_sum]

include W0 Slices N in
/-- The actual connected-pattern full-kernel limit is bounded by the two
original printed AH contributions; no slot-independent model replaces I_H. -/
theorem planar_profile_limit_le_printed (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 ENNReal.ofReal (planarProfileLimit M a0 k1 a1 k2 st0 st1 lam f T)≤
 ENNReal.ofReal (typeFunctional M a0 k1 st0 lam f T)*
 ENNReal.ofReal (typeFunctional M a1 k2 st1 lam f T):=by
 rw [planar_profile_limit_ofReal M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1 gs ns hg lam hlam hd f T B hf hpos]
 exact actual_model_type_le_printed_product M W0 Slices N a0 k1 a1 k2 st0 st1 hk0 hk1 lam hlam f T B hf hpos (2*T)

def planarMeanContribution (q0 q1:ℕ×ℕ)(f:ℝ→ℝ)(T:ℝ)(g n:ℕ):ℝ:=
 if h0:Stable 0 (q0.1+q0.2)∧1≤q0.2 then
  if h1:Stable 0 (q1.1+q1.2)∧1≤q1.2 then
   planarProfileMean M q0.1 q0.2 q1.1 q1.2 h0.1 h1.1 f T g n
  else 0
 else 0

def planarLimitContribution (q0 q1:ℕ×ℕ)(lam:ℝ)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 if h0:Stable 0 (q0.1+q0.2)∧1≤q0.2 then
  if h1:Stable 0 (q1.1+q1.2)∧1≤q1.2 then
   planarProfileLimit M q0.1 q0.2 q1.1 q1.2 h0.1 h1.1 lam f T
  else 0
 else 0

include W0 Slices N in
theorem planar_contribution_mean_tendsto (q0 q1:ℕ×ℕ)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>planarMeanContribution M q0 q1 f T (gs m) (ns m)) atTop
 (𝓝 (planarLimitContribution M q0 q1 lam f T)):=by
 unfold planarMeanContribution planarLimitContribution
 split_ifs with h0 h1
 · exact planar_profile_mean_tendsto M W0 Slices N _ _ _ _ h0.1 h1.1 h0.2 h1.2
    gs ns hg lam hlam hd f T B hf
 all_goals exact tendsto_const_nhds

include W0 Slices N in
theorem planar_contribution_limit_le (q0 q1:ℕ×ℕ)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 planarLimitContribution M q0 q1 lam f T≤
 typeContribution M q0 lam f T*typeContribution M q1 lam f T:=by
 unfold planarLimitContribution typeContribution
 split_ifs with h0 h1
 · have he:=planar_profile_limit_le_printed M W0 Slices N _ _ _ _ h0.1 h1.1 h0.2 h1.2
    gs ns hg lam hlam hd f T B hf hpos
   rw [←ENNReal.ofReal_mul (actual_type_nonneg M _ _ h0.1 lam hlam f T hpos)] at he
   exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (actual_type_nonneg M _ _ h0.1 lam hlam f T hpos)
     (actual_type_nonneg M _ _ h1.1 lam hlam f T hpos))).mp he
 all_goals simp only [mul_zero,zero_mul,le_refl]

include W0 Slices N in
/-- The finite actual AH allocation means have an explicit scalar limit
whose upper bound is the original Ω_ns², for nonnegative original H. -/
theorem actual_planar_finite_mean_with_upper
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 ∃L:ℝ,
 Tendsto (fun m=>∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
  planarMeanContribution M q0 q1 f T (gs m) (ns m)) atTop (𝓝 L) ∧
 L≤(nonsimpleFunctional M lam f T)^2:=by
 refine ⟨∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,planarLimitContribution M q0 q1 lam f T,?_,?_⟩
 · exact tendsto_finsetSum _ (fun q0 _=>tendsto_finsetSum _ (fun q1 _=>
    planar_contribution_mean_tendsto M W0 Slices N q0 q1 gs ns hg lam hlam hd f T B hf))
 · calc
    _≤∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
      typeContribution M q0 lam f T*typeContribution M q1 lam f T:=by
     apply Finset.sum_le_sum
     intro q0 _
     apply Finset.sum_le_sum
     intro q1 _
     exact planar_contribution_limit_le M W0 Slices N q0 q1 gs ns hg lam hlam hd f T B hf hpos
    _=(∑q∈finiteTypeSet T,typeContribution M q lam f T)^2:=by rw [pow_two,Finset.sum_mul_sum]
    _=_:=by rw [←nonsimpleFunctional_eq_finite M
      (Classical.intrinsic_fibre_source W0 Slices M N) f T B hf lam]

def genusMeanContribution (q0 q1:ℕ×ℕ)(z0 z1:ℕ)(f:ℝ→ℝ)(T:ℝ)(g n:ℕ):ℝ:=
 if h0:Stable z0 (q0.1+q0.2)∧1≤q0.2 then
  if h1:Stable z1 (q1.1+q1.2)∧1≤q1.2 then
   (((q0.2.factorial:ℝ)*(q1.2.factorial:ℝ))⁻¹)*
   ∑p:{p:SlotPattern (q0.2+q1.2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
    (∫y,actualDensity M p.val z0 z1 q0.1 q1.1 h0.1 h1.1 f T g n y ∂positiveLengthMeasure)/(g:ℝ)^2
  else 0
 else 0

include W0 Slices N in
/-- The same actual full kernel for every fixed genus pair: positive
selected genus contributes zero, rather than being omitted by definition. -/
theorem genus_contribution_mean_tendsto (q0 q1:ℕ×ℕ)(z0 z1:ℕ)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>genusMeanContribution M q0 q1 z0 z1 f T (gs m) (ns m)) atTop
 (𝓝 (if z0=0∧z1=0 then planarLimitContribution M q0 q1 lam f T else 0)):=by
 by_cases hz:z0=0∧z1=0
 · obtain ⟨rfl,rfl⟩:=hz
   simpa only [and_self,ite_true,genusMeanContribution,planarMeanContribution,planarProfileMean] using
    planar_contribution_mean_tendsto M W0 Slices N q0 q1 gs ns hg lam hlam hd f T B hf
 · rw [ite_eq_right hz]
   unfold genusMeanContribution
   split_ifs with h0 h1
   · have he:∀p:{p:SlotPattern (q0.2+q1.2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
      Tendsto (fun m=>(∫y,actualDensity M p.val z0 z1 q0.1 q1.1 h0.1 h1.1 f T (gs m) (ns m) y
        ∂positiveLengthMeasure)/(gs m:ℝ)^2) atTop (𝓝 (0:ℝ)):=by
      intro p
      have ht:=actual_full_second_mean_tendsto M p.val W0 Slices N p.property z0 z1 q0.1 q1.1
       h0.1 h1.1 h0.2 h1.2 gs ns hg lam hlam hd f T B hf
      have hn:z0≠0∨z1≠0:=by tauto
      simp_rw [actual_nonplanar_model_zero (G:=G) p.val z0 z1 q0.1 q1.1 hn] at ht
      simpa only [mul_zero,integral_zero] using ht
     have hs:=(tendsto_finsetSum Finset.univ (fun p _=>he p)).const_mul
      (((q0.2.factorial:ℝ)*(q1.2.factorial:ℝ))⁻¹)
     simpa only [Finset.sum_const_zero,mul_zero] using hs
   all_goals exact tendsto_const_nhds

include W0 Slices N in
/-- ALL finite source genus/cusp/type allocations and ALL connected source
patterns converge. The original nonnegative second-order upper constant is
Ω_ns²; no source statistic or variance bound is accepted as an input. -/
theorem actual_finite_second_mean_with_upper
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 ∃L:ℝ,
 Tendsto (fun m=>∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
  ∑z0:Fin (⌊2*T/Real.pi⌋₊+3),∑z1:Fin (⌊2*T/Real.pi⌋₊+3),
   genusMeanContribution M q0 q1 z0.val z1.val f T (gs m) (ns m)) atTop (𝓝 L) ∧
 L≤(nonsimpleFunctional M lam f T)^2:=by
 let K:=⌊2*T/Real.pi⌋₊+3
 have hK:0<K:=by dsimp [K];omega
 let z:Fin K:=⟨0,hK⟩
 have hz(v:Fin K):v.val=0↔v=z:=by
  constructor
  · intro h;exact Fin.ext h
  · intro h;rw [h]
 have hcollapse(A:ℝ):
  (∑z0:Fin K,∑z1:Fin K,if z0.val=0∧z1.val=0 then A else 0)=A:=by
  simp_rw [hz,ite_and]
  simp
 let L:=∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,planarLimitContribution M q0 q1 lam f T
 refine ⟨L,?_,?_⟩
 · have ht:=tendsto_finsetSum (finiteTypeSet T) (fun q0 _=>
    tendsto_finsetSum (finiteTypeSet T) (fun q1 _=>
     tendsto_finsetSum Finset.univ (fun z0 _=>tendsto_finsetSum Finset.univ (fun z1 _=>
      genus_contribution_mean_tendsto M W0 Slices N q0 q1 (z0:Fin K).val (z1:Fin K).val
       gs ns hg lam hlam hd f T B hf))))
   simp_rw [hcollapse] at ht
   exact ht
 · calc
    _≤∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
      typeContribution M q0 lam f T*typeContribution M q1 lam f T:=by
     apply Finset.sum_le_sum
     intro q0 _
     apply Finset.sum_le_sum
     intro q1 _
     exact planar_contribution_limit_le M W0 Slices N q0 q1 gs ns hg lam hlam hd f T B hf hpos
    _=(∑q∈finiteTypeSet T,typeContribution M q lam f T)^2:=by rw [pow_two,Finset.sum_mul_sum]
    _=_:=by rw [←nonsimpleFunctional_eq_finite M
      (Classical.intrinsic_fibre_source W0 Slices M N) f T B hf lam]

include W0 Slices N in
/-- Numerical second-order limsup for the literal finite actual AH
allocation sum. This is not an assumed ambient second-moment formula. -/
theorem actual_finite_second_limsup
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 atTop.limsup (fun m=>∑q0∈finiteTypeSet T,∑q1∈finiteTypeSet T,
  ∑z0:Fin (⌊2*T/Real.pi⌋₊+3),∑z1:Fin (⌊2*T/Real.pi⌋₊+3),
   genusMeanContribution M q0 q1 z0.val z1.val f T (gs m) (ns m))≤
 (nonsimpleFunctional M lam f T)^2:=by
 obtain ⟨L,hL,hB⟩:=actual_finite_second_mean_with_upper M W0 Slices N
  gs ns hg lam hlam hd f T B hf hpos
 rw [hL.limsup_eq]
 exact hB

end WP.V5.OrbitalS2
