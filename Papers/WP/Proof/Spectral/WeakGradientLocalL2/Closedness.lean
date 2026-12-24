import Papers.WP.Proof.Spectral.WeakGradientLocalL2.Pairing

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.Spectral.WeakL2Closed
open WP.V5.Stage1.FermiCollar.ClassicalTargets

lemma compact_memLp_two_integrable (K:Set Plane)(hK:IsCompact K)
 (f:Plane→ℂ)(hf:MemLp f 2 (volume.restrict K)):
 IntegrableOn f K volume:=by
 let :IsFiniteMeasure (volume.restrict K):=⟨by
   rw [Measure.restrict_apply_univ]
   exact hK.measure_lt_top⟩
 exact hf.integrable (by norm_num)

lemma real_continuous_compact_memLp (K:Set Plane)(hK:IsCompact K)
 (phi:Plane→ℝ)(hphi:Continuous phi):
 MemLp (fun x=>(phi x:ℂ)) 2 (volume.restrict K):=by
 have hc:Continuous (fun x=>(phi x:ℂ)):=Complex.continuous_ofReal.comp hphi
 exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
   ((hc.norm.pow 2).continuousOn.integrableOn_compact hK)

/-- A compactly supported test reads ONLY the same compact part of an
open chart. There is no whole-chart finite-mass assumption. -/
theorem local_test_pairing_tendsto (Omega:Set Plane)(hO:IsOpen Omega)
 (K:Set Plane)(hK:IsCompact K)(hKO:K⊆Omega)
 (F:ℕ→Plane→ℂ)(f:Plane→ℂ)
 (hF:∀i,MemLp (F i) 2 (volume.restrict K))
 (hf:MemLp f 2 (volume.restrict K))
 (h:Tendsto (fun i=>eLpNorm (F i-f) 2 (volume.restrict K)) atTop (nhds 0))
 (phi:Plane→ℝ)(hphi:Continuous phi)(hzero:∀x,x∉K→phi x=0):
 Tendsto (fun i=>∫x in Omega,F i x*(phi x:ℂ)) atTop
   (nhds (∫x in Omega,f x*(phi x:ℂ))):=by
 have ht:Tendsto (fun i=>(hF i).toLp (F i)) atTop (nhds (hf.toLp f)):=
   tendsto_iff_edist_tendsto_0.mpr (by simpa only [Lp.edist_toLp_toLp] using h)
 have he (g:Plane→ℂ):
   (∫x in Omega,g x*(phi x:ℂ))=∫x in K,g x*(phi x:ℂ):=by
   exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet hKO
     (fun x hx=>by rw [hzero x hx.2,Complex.ofReal_zero,mul_zero])
 simp_rw [he]
 exact test_pairing_tendsto _ F f hF hf ht phi (real_continuous_compact_memLp K hK phi hphi)

/-- ORIGINAL complex distributional weak gradients are closed under
strong LOCAL L2 convergence of all three components. This proves the
compact-test passage; no general H1 completion prior is invoked. -/
theorem weakGradientOn_of_local_L2_limit
 (Omega:Set Plane)(hO:IsOpen Omega)
 (F GX GY:ℕ→Plane→ℂ)(f gx gy:Plane→ℂ)
 (hW:∀i,WeakGradientOn Omega (F i) (GX i) (GY i))
 (hseq:∀K:Set Plane,IsCompact K→K⊆Omega→∀i,
   MemLp (F i) 2 (volume.restrict K) ∧
   MemLp (GX i) 2 (volume.restrict K) ∧MemLp (GY i) 2 (volume.restrict K))
 (hlim:∀K:Set Plane,IsCompact K→K⊆Omega→
   MemLp f 2 (volume.restrict K) ∧
   MemLp gx 2 (volume.restrict K) ∧MemLp gy 2 (volume.restrict K))
 (hconv:∀K:Set Plane,IsCompact K→K⊆Omega→
   Tendsto (fun i=>eLpNorm (F i-f) 2 (volume.restrict K)) atTop (nhds 0) ∧
   Tendsto (fun i=>eLpNorm (GX i-gx) 2 (volume.restrict K)) atTop (nhds 0) ∧
   Tendsto (fun i=>eLpNorm (GY i-gy) 2 (volume.restrict K)) atTop (nhds 0)):
 WeakGradientOn Omega f gx gy:=by
 have hf:LocallyIntegrableOn f Omega volume:=by
   apply (locallyIntegrableOn_iff hO.isLocallyClosed).mpr
   intro K hKO hK
   exact compact_memLp_two_integrable K hK f (hlim K hK hKO).1
 have hx:LocallyIntegrableOn gx Omega volume:=by
   apply (locallyIntegrableOn_iff hO.isLocallyClosed).mpr
   intro K hKO hK
   exact compact_memLp_two_integrable K hK gx (hlim K hK hKO).2.1
 have hy:LocallyIntegrableOn gy Omega volume:=by
   apply (locallyIntegrableOn_iff hO.isLocallyClosed).mpr
   intro K hKO hK
   exact compact_memLp_two_integrable K hK gy (hlim K hK hKO).2.2
 refine ⟨hf,hx,hy,?_⟩
 intro phi hphi hc hsupport
 let K:=tsupport phi
 have hK:IsCompact K:=hc
 have hKO:K⊆Omega:=hsupport
 have h0:=hconv K hK hKO
 have hM:=hlim K hK hKO
 have hS:=hseq K hK hKO
 have htest:Continuous phi:=hphi.continuous
 have hdx:Continuous (testX phi):=
   (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
 have hdy:Continuous (testY phi):=
   (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
 have hzero:∀x,x∉K→phi x=0:=fun x hx=>image_eq_zero_of_notMem_tsupport hx
 have hzerox:∀x,x∉K→testX phi x=0:=by
   intro x hx
   rw [testX,fderiv_of_notMem_tsupport ℝ hx]
   simp only [zero_apply]
 have hzeroy:∀x,x∉K→testY phi x=0:=by
   intro x hx
   rw [testY,fderiv_of_notMem_tsupport ℝ hx]
   simp only [zero_apply]
 have tfx:=local_test_pairing_tendsto Omega hO K hK hKO F f
   (fun i=>(hS i).1) hM.1 h0.1 (testX phi) hdx hzerox
 have tfy:=local_test_pairing_tendsto Omega hO K hK hKO F f
   (fun i=>(hS i).1) hM.1 h0.1 (testY phi) hdy hzeroy
 have tx:=local_test_pairing_tendsto Omega hO K hK hKO GX gx
   (fun i=>(hS i).2.1) hM.2.1 h0.2.1 phi htest hzero
 have ty:=local_test_pairing_tendsto Omega hO K hK hKO GY gy
   (fun i=>(hS i).2.2) hM.2.2 h0.2.2 phi htest hzero
 constructor
 · apply tendsto_nhds_unique tfx
   exact tx.neg.congr' (Eventually.of_forall fun i=>(hW i).2.2.2 phi hphi hc hsupport |>.1.symm)
 · apply tendsto_nhds_unique tfy
   exact ty.neg.congr' (Eventually.of_forall fun i=>(hW i).2.2.2 phi hphi hc hsupport |>.2.symm)

end WP.V5.Spectral.WeakL2Closed
