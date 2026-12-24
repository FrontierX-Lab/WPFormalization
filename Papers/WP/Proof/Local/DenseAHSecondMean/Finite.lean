import Papers.WP.Proof.Local.DenseAHSecondMean.Model
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Aggregate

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
open WP.V5.Stage1.OrbitalEndpoint

/-- Exact critical c2 AH integral, with both slot factorials and ONE
physical edge Jacobian. -/
def criticalProfileLimit (a0 k1 a1 k2:ℕ)(st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))
 (f:ℝ→ℝ)(T:ℝ):ℝ:=
 (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)*
 ∑p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
  ∫y,actualRootWeight M p.val 0 0 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   criticalModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
    (rootProfile p.val 0 0) (rootProfile p.val a0 a1) y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T))

def criticalPairContribution (q0 q1:ℕ×ℕ)(f:ℝ→ℝ)(T:ℝ):ℝ:=
 if h0:Stable 0 (q0.1+q0.2)∧1≤q0.2 then
  if h1:Stable 0 (q1.1+q1.2)∧1≤q1.2 then
   criticalProfileLimit M q0.1 q0.2 q1.1 q1.2 h0.1 h1.1 f T
  else 0
 else 0

/-- The existing ACTUAL genus contribution in source n² scale. -/
def genusNMeanContribution (q0 q1:ℕ×ℕ)(z0 z1:ℕ)(f:ℝ→ℝ)(T:ℝ)(g n:ℕ):ℝ:=
 ((g:ℝ)/(n:ℝ))^2*genusMeanContribution M q0 q1 z0 z1 f T g n

variable {H:HyperbolicCurveGeometry.{u,v,w} G}
 {A:WP.External.HyperbolicPacking.AmbientRealization H}
 {hc:WP.V5.Local.Joint.CompleteAmbient A}{SB:WP.V5.Local.Joint.SourceBundle A hc}
 (W0:WP.V5.Local.WPSource.ClassicalWPSource SB)
 (Slices:WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
 (N:WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)

include W0 Slices N in
theorem critical_profile_model_tendsto (a0 k1 a1 k2:ℕ)
 (st0:Stable 0 (a0+k1))(st1:Stable 0 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun lam:ℝ=>planarProfileLimit M a0 k1 a1 k2 st0 st1 lam f T/lam^2) atTop
  (𝓝 (criticalProfileLimit M a0 k1 a1 k2 st0 st1 f T)):=by
 have ht:=(tendsto_finsetSum Finset.univ (fun (p:{p:SlotPattern (k1+k2)//(twoRootSkeleton p (Equiv.refl _)).Connected}) _=>two_root_model_integral_critical M p.val
  W0 Slices N p.property 0 0 a0 a1 st0 st1 hk0 hk1 gs ns hg hd f T B (2*T) hf
   (by have hT:=hf.1;positivity))).const_mul (((k1.factorial:ℝ)*(k2.factorial:ℝ))⁻¹)
 change Tendsto _ atTop (𝓝 (criticalProfileLimit M a0 k1 a1 k2 st0 st1 f T)) at ht
 apply ht.congr'
 filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
 dsimp only [planarProfileLimit]
 field_simp

include W0 Slices N in
theorem critical_pair_model_tendsto (q0 q1:ℕ×ℕ)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun lam:ℝ=>planarLimitContribution M q0 q1 lam f T/lam^2) atTop
  (𝓝 (criticalPairContribution M q0 q1 f T)):=by
 unfold planarLimitContribution criticalPairContribution
 split_ifs with h0 h1
 · exact critical_profile_model_tendsto M W0 Slices N _ _ _ _ h0.1 h1.1 h0.2 h1.2 gs ns hg hd f T B hf
 all_goals simpa only [zero_div] using tendsto_const_nhds

include W0 Slices N in
/-- Every critical two-root contribution is bounded by the SAME printed
critical type product. This is a proved deterministic integral bound,
not an assumed actual second moment. -/
theorem critical_pair_contribution_upper (q0 q1:ℕ×ℕ)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 criticalPairContribution M q0 q1 f T≤
  criticalTypeContribution M q0 f T*criticalTypeContribution M q1 f T:=by
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 apply le_of_tendsto_of_tendsto
  (critical_pair_model_tendsto M W0 Slices N q0 q1 gs ns hg hd f T B hf)
  ((typeContribution_div_tendsto M hr f T B hf q0).mul
   (typeContribution_div_tendsto M hr f T B hf q1))
 filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
 have h:=planar_contribution_limit_le M W0 Slices N q0 q1 (fun n=>n)
  (fun n=>Nat.floor (lam*(n:ℝ))) tendsto_id lam hlam
  (by simpa only [Function.comp_def] using
    (tendsto_nat_floor_mul_div_atTop hlam.le).comp tendsto_natCast_atTop_atTop) f T B hf hpos
 convert div_le_div_of_nonneg_right h (sq_nonneg lam) using 1; ring

include W0 Slices N in
/-- Any genuine finite inherited-type prefix is bounded by the full
canonical critical Ω_ns², without discarding types or presupposing L1. -/
theorem critical_finite_pair_upper (Q:Finset (ℕ×ℕ))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 (∑q0∈Q,∑q1∈Q,criticalPairContribution M q0 q1 f T)≤
  (criticalNonsimpleFunctional M f T)^2:=by
 have hr:=Classical.intrinsic_fibre_source W0 Slices M N
 have hNon(q:ℕ×ℕ):0≤criticalTypeContribution M q f T:=by
  apply ge_of_tendsto (typeContribution_div_tendsto M hr f T B hf q)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with lam hlam
  exact div_nonneg (actual_typeContribution_nonneg M q lam hlam f T hpos) hlam.le
 have hp:0≤(∑q∈Q,criticalTypeContribution M q f T):=Finset.sum_nonneg (fun q _=>hNon q)
 have hle:(∑q∈Q,criticalTypeContribution M q f T)≤criticalNonsimpleFunctional M f T:=by
  change _≤∑'q,criticalTypeContribution M q f T
  exact (criticalNonsimple_hasSum M hr f T B hf).summable.sum_le_tsum Q (fun q _=>hNon q)
 calc
  _≤∑q0∈Q,∑q1∈Q,criticalTypeContribution M q0 f T*criticalTypeContribution M q1 f T:=by
   apply Finset.sum_le_sum
   intro q0 _
   apply Finset.sum_le_sum
   intro q1 _
   exact critical_pair_contribution_upper M W0 Slices N q0 q1 gs ns hg hd f T B hf hpos
  _=(∑q∈Q,criticalTypeContribution M q f T)^2:=by rw [pow_two,Finset.sum_mul_sum]
  _≤_:=by nlinarith


include W0 Slices N in
/-- The existing actual full-genus source contribution in n² scale has
its critical AH limit, including the exact positive-genus zero branch. -/
theorem genus_n_contribution_tendsto (q0 q1:ℕ×ℕ)(z0 z1:ℕ)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>genusNMeanContribution M q0 q1 z0 z1 f T (gs m) (ns m)) atTop
  (𝓝 (if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0)):=by
 by_cases h0:Stable z0 (q0.1+q0.2)∧1≤q0.2
 · by_cases h1:Stable z1 (q1.1+q1.2)∧1≤q1.2
   · have ht:=(tendsto_finsetSum Finset.univ
      (fun(p:{p:SlotPattern (q0.2+q1.2)//(twoRootSkeleton p (Equiv.refl _)).Connected}) _=>
       actual_full_dense_second_mean_tendsto M p.val W0 Slices N p.property z0 z1 q0.1 q1.1
        h0.1 h1.1 h0.2 h1.2 gs ns hg hd f T B hf)).const_mul
       (((q0.2.factorial:ℝ)*(q1.2.factorial:ℝ))⁻¹)
     have he:(((q0.2.factorial:ℝ)*(q1.2.factorial:ℝ))⁻¹)*
       (∑p:{p:SlotPattern (q0.2+q1.2)//(twoRootSkeleton p (Equiv.refl _)).Connected},
        ∫y,actualRootWeight M p.val z0 z1 q0.1 q1.1 h0.1 h1.1 f T y*(∏e,y.val e)*
         criticalModel P G (twoRootSkeleton p.val (Equiv.refl _)) (roots p.val)
          (rootProfile p.val z0 z1) (rootProfile p.val q0.1 q1.1) y.val
         ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.val.Edge) (2*T)))=
       if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0:=by
      by_cases hz:z0=0∧z1=0
      · obtain ⟨rfl,rfl⟩:=hz
        simp only [and_self,ite_true,criticalPairContribution,dite_eq_left h0,dite_eq_left h1,criticalProfileLimit]
      · rw [ite_eq_right hz]
        have hn:z0≠0∨z1≠0:=by tauto
        refine mul_eq_zero_of_right _ ?_
        apply Finset.sum_eq_zero
        intro p _
        apply integral_eq_zero_of_ae
        exact Eventually.of_forall (fun y=>by
         dsimp only
         rw [two_root_critical_nonplanar_zero (G:=G) p.val p.property z0 z1 q0.1 q1.1 h0.1 h1.1 hn y,mul_zero]
         rfl)
     rw [he] at ht
     apply ht.congr'
     filter_upwards [hg.eventually_ge_atTop 1,hd.eventually (eventually_gt_atTop (0:ℝ))] with m hgm hnm
     have hgr:(gs m:ℝ)≠0:=Nat.cast_ne_zero.mpr (by omega)
     have hnr:(ns m:ℝ)≠0:=fun hz=>by simp only [hz,zero_div,lt_self_iff_false] at hnm
     dsimp only [genusNMeanContribution,genusMeanContribution]
     simp only [dite_eq_left h0,dite_eq_left h1]
     simp_rw [←Finset.sum_div]
     field_simp
   · have hz: (if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0)=0:=by
      split_ifs with hz
      · obtain ⟨rfl,rfl⟩:=hz
        simp only [criticalPairContribution,dite_eq_right h1,dite_eq_left h0]
      · rfl
     simp only [hz,genusNMeanContribution,genusMeanContribution,dite_eq_left h0,dite_eq_right h1,mul_zero]
     exact tendsto_const_nhds
 · have hz: (if z0=0∧z1=0 then criticalPairContribution M q0 q1 f T else 0)=0:=by
    split_ifs with hz
    · obtain ⟨rfl,rfl⟩:=hz
      simp only [criticalPairContribution,dite_eq_right h0]
    · rfl
   simp only [hz,genusNMeanContribution,genusMeanContribution,dite_eq_right h0,mul_zero]
   exact tendsto_const_nhds

include W0 Slices N in
/-- COMPLETE actual AH second-order numerical supplier in original n²
normalization. Every finite type/genus box and all connected source
patterns remain; the limiting upper constant is SAME critical Ω_ns². -/
theorem actual_finite_dense_second_mean_with_upper (Q:Finset (ℕ×ℕ))(K:ℕ)(hK:0<K)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hpos:∀t,0≤f t):
 ∃L:ℝ,
  Tendsto (fun m=>∑q0∈Q,∑q1∈Q,∑z0:Fin K,∑z1:Fin K,
   genusNMeanContribution M q0 q1 z0.val z1.val f T (gs m) (ns m)) atTop (𝓝 L) ∧
  L≤(criticalNonsimpleFunctional M f T)^2:=by
 let z:Fin K:=⟨0,hK⟩
 have hz(v:Fin K):v.val=0↔v=z:=by
  constructor
  · intro h;exact Fin.ext h
  · intro h;rw [h]
 have hcollapse(C:ℝ):
  (∑z0:Fin K,∑z1:Fin K,if z0.val=0∧z1.val=0 then C else 0)=C:=by
  simp_rw [hz,ite_and]
  simp
 refine ⟨∑q0∈Q,∑q1∈Q,criticalPairContribution M q0 q1 f T,?_,
  critical_finite_pair_upper M W0 Slices N Q gs ns hg hd f T B hf hpos⟩
 have ht:=tendsto_finsetSum Q (fun q0 _=>tendsto_finsetSum Q (fun q1 _=>
  tendsto_finsetSum Finset.univ (fun z0 _=>tendsto_finsetSum Finset.univ (fun z1 _=>
   genus_n_contribution_tendsto M W0 Slices N q0 q1 (z0:Fin K).val (z1:Fin K).val gs ns hg hd f T B hf))))
 simp_rw [hcollapse] at ht
 exact ht

end WP.V5.DenseAHSecond
