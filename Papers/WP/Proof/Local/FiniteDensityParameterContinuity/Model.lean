import Papers.WP.Proof.Local.SphereFamilyEndpoint.Cap
import Papers.WP.Proof.Combinatorics.LeadingLimit.Model
import Papers.WP.Proof.Geometry.SimpleOrbitalFunctional.Density

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Local.FiniteParameter
open Set Filter WP.External WP.Critical
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.ProfilePower WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.ActualBoundaryGraph
variable {r q:ℕ}

/-- The SAME physical saddle is genuinely continuous at every positive
finite density. No additional parameter-continuity field is supplied. -/
theorem physical_saddle_continuousAt (lam0:ℝ)(h0:0<lam0):
    ContinuousAt (fun lam:ℝ=>XR (densityY lam)) lam0:=by
  exact XR_continuous.continuousAt.comp
    (WP.Analysis.chain_densityY_continuousOn.continuousAt (Ici_mem_nhds h0))

private theorem uniform_on_of_moving {T:Type*}(f:ℝ→T→ℝ)(A:Set T)(lam0:ℝ)
    (h:∀(ls:ℕ→ℝ),Tendsto ls atTop (𝓝 lam0)→∀(xs:ℕ→T),(∀n,xs n∈A)→
      Tendsto (fun n=>f (ls n) (xs n)-f lam0 (xs n)) atTop (𝓝 (0:ℝ))):
    TendstoUniformlyOn f (f lam0) (𝓝 lam0) A:=by
  apply tendstoUniformlyOn_of_seq_tendstoUniformlyOn
  intro ls hlim
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  by_contra hbad
  have hex:∀N:ℕ,∃n:ℕ,N≤n ∧∃x:T,x∈A ∧ eps≤dist (f lam0 x) (f (ls n) x):=by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_lt,not_and,exists_prop] using hbad
  choose ns hns xs hxs herr using hex
  have hn:Tendsto ns atTop atTop:=tendsto_atTop_mono hns tendsto_id
  have ht:=h (ls ∘ ns) (hlim.comp hn) xs hxs
  obtain ⟨n,hn'⟩:=(Metric.tendsto_nhds.mp ht eps heps).exists
  exact (not_lt_of_ge (herr n)) (by simpa only [Function.comp_def,Real.dist_eq,sub_zero,abs_sub_comm] using hn')

private lemma uniform_moving_sample {T:Type*}(f:ℝ→T→ℝ)(A:Set T)(lam0:ℝ)
    (hu:TendstoUniformlyOn f (f lam0) (𝓝 lam0) A)(ls:ℕ→ℝ)
    (hlim:Tendsto ls atTop (𝓝 lam0))(xs:ℕ→T)(hx:∀n,xs n∈A):
    Tendsto (fun n=>f (ls n) (xs n)-f lam0 (xs n)) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [hlim.eventually (Metric.tendstoUniformlyOn_iff.mp hu eps heps)] with n hn
  simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hn (xs n) (hx n)

/-- Actual boundary-profile products vary uniformly over the entire
physical box when the original positive density varies locally. -/
theorem boundary_product_parameter_uniform (p:ℕ)(L0 lam0:ℝ)(h0:0<lam0):
    TendstoUniformlyOn
      (fun (lam:ℝ)(L:Fin p→ℝ)=>∏i,boundaryFactor (densityY lam) (L i))
      (fun L=>∏i,boundaryFactor (densityY lam0) (L i))
      (𝓝 lam0) {L|∀i,L i∈Icc (0:ℝ) L0}:=by
  obtain ⟨B,hB,hBound⟩:=boundaryFactor_product_uniform_compact_bound p L0
  have hBp:0<B:=zero_lt_one.trans_le hB
  have hYlim: Tendsto densityY (𝓝 lam0) (𝓝 (densityY lam0)):=
    (WP.Analysis.chain_densityY_continuousOn.continuousAt (Ici_mem_nhds h0)).tendsto
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  obtain ⟨delta,hd,hMod⟩:=boundaryFactor_product_uniform_relative_continuity p L0
    (eps/(2*B)) (by positivity)
  filter_upwards [eventually_ge_nhds h0,Metric.tendsto_nhds.mp hYlim delta hd] with lam hlam hdist
  intro L hL
  have hY:densityY lam∈Icc (0:ℝ) y₀:=
    ⟨(WP.Analysis.densityY_spec lam hlam).1.1,(WP.Analysis.densityY_spec lam hlam).1.2.le⟩
  have hY0:densityY lam0∈Icc (0:ℝ) y₀:=
    ⟨(WP.Analysis.densityY_spec lam0 h0.le).1.1,(WP.Analysis.densityY_spec lam0 h0.le).1.2.le⟩
  have hh:=hMod _ hY _ hY0 L hL (by simpa only [Real.dist_eq] using hdist)
  have hb:0<∏i,boundaryFactor (densityY lam0) (L i):=
    zero_lt_one.trans_le (one_le_boundaryFactor_product _ L)
  have he:(∏i,boundaryFactor (densityY lam) (L i))-(∏i,boundaryFactor (densityY lam0) (L i))=
      (∏i,boundaryFactor (densityY lam0) (L i))*
        ((∏i,boundaryFactor (densityY lam) (L i))/(∏i,boundaryFactor (densityY lam0) (L i))-1):=by
    field_simp
  rw [Real.dist_eq,abs_sub_comm,he,abs_mul,abs_of_pos hb]
  calc
    _≤B*(eps/(2*B)):=mul_le_mul (hBound _ hY0 L hL) hh (abs_nonneg _) hBp.le
    _=eps/2:=by field_simp
    _<eps:=by linarith

/-- Real moving-length convergence of the actual SAME amplitude. The
original root WP volume need not converge: its proved box bound suffices. -/
theorem actual_amplitude_parameter_moving (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)
    (hRoot:∀i∈U,WP.Stable (h i) (S.degree i+d i))
    (root:Fin q)(L0:ℝ)(hL0:0≤L0)(lam0:ℝ)(h0:0<lam0)(ls:ℕ→ℝ)(hlim:Tendsto ls atTop (𝓝 lam0))
    (xs:ℕ→Fin r→ℝ)(hbox:∀n e,xs n e∈Icc (0:ℝ) L0):
    Tendsto (fun n=>fixedAmplitude P G S U h d root (ls n) (xs n)-
      fixedAmplitude P G S U h d root lam0 (xs n)) atTop (𝓝 0):=by
  let s:ℤ:=((∑i∈U,d i):ℤ)-(S.degree root:ℤ)
  let Q:ℝ:=(2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
  have hQ:0<Q:=by dsimp only [Q];positivity
  have hp: Tendsto (fun n=>XR (densityY (ls n))^s) atTop (𝓝 ((XR (densityY lam0))^s)):=
    ((physical_saddle_continuousAt lam0 h0).tendsto.comp hlim).zpow₀ s (Or.inl (WP.V5.Stage1.SimpleFunctional.positive_parent_mem lam0 h0).1.ne')
  have hpd:Tendsto (fun n=>XR (densityY (ls n))^s-(XR (densityY lam0))^s) atTop (𝓝 0):=by
    simpa only [sub_self] using hp.sub_const ((XR (densityY lam0))^s)
  have hLs:∀n i,physicalLengths S (xs n) root i∈Icc (0:ℝ) L0:=
    fun n i=>original_physical_lengths_box S L0 (xs n) (hbox n) root i
  have hbd:=uniform_moving_sample _ _ _ (boundary_product_parameter_uniform (S.degree root) L0 lam0 h0)
    ls hlim (fun n=>physicalLengths S (xs n) root) hLs
  obtain ⟨B,hB,hBound⟩:=boundaryFactor_product_uniform_compact_bound (S.degree root) L0
  have hb:∀ᶠn in atTop,|∏i,boundaryFactor (densityY (ls n)) (physicalLengths S (xs n) root i)|≤B:=by
    filter_upwards [hlim.eventually (eventually_ge_nhds h0)] with n hn
    have hY:densityY (ls n)∈Icc (0:ℝ) y₀:=by
      have hh:=(WP.Analysis.densityY_spec (ls n) hn).1
      exact ⟨hh.1,hh.2.le⟩
    rw [abs_of_pos (Finset.prod_pos (fun i _=>boundaryFactor_pos _ _))]
    exact hBound _ hY _ (hLs n)
  have hi:=(bdd_le_mul_tendsto_zero' B hb hpd).add (hbd.const_mul ((XR (densityY lam0))^s))
  simp only [mul_zero,add_zero] at hi
  let R:ℝ:=Q*(rootBoxConstant P G S U h d L0+1)
  have hr:∀ᶠn in atTop,|Q*rootVolumeProduct P G S U h d (xs n)|≤R:=by
    apply Eventually.of_forall
    intro n
    have hh:=actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 (xs n) (hbox n)
    rw [abs_of_nonneg (mul_nonneg hQ.le hh.1)]
    exact mul_le_mul_of_nonneg_left (hh.2.trans (by linarith)) hQ.le
  have ht:=bdd_le_mul_tendsto_zero' R hr hi
  apply ht.congr'
  exact Eventually.of_forall (fun n=>by dsimp only [fixedAmplitude,s,Q];ring)

/-- Each original candidate has its actual fixed-parameter cap/root limit,
uniformly against arbitrary moving physical lengths in the original box. -/
theorem actual_candidate_parameter_moving (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)(h d:Fin q→ℕ)
    (hRoot:∀i∈U,WP.Stable (h i) (S.degree i+d i))
    (root:Fin q)(hr:root∈leadingCandidates S U h)
    (L0:ℝ)(hL0:0≤L0)(lam0:ℝ)(h0:0<lam0)(ls:ℕ→ℝ)(hlim:Tendsto ls atTop (𝓝 lam0))
    (xs:ℕ→Fin r→ℝ)(hbox:∀n e,xs n e∈Icc (0:ℝ) L0):
    Tendsto (fun n=>fixedAmplitude P G S U h d root (ls n) (xs n)*
        capProductValue P G (capVertices U root).card (capDegrees S U root)
          (capLengths S U root (xs n)) (XR (densityY (ls n)))-
      fixedAmplitude P G S U h d root lam0 (xs n)*
        capProductValue P G (capVertices U root).card (capDegrees S U root)
          (capLengths S U root (xs n)) (XR (densityY lam0))) atTop (𝓝 0):=by
  have hd:=candidate_cap_degrees_one S hS U hU h root hr
  have hp:∀i,1≤capDegrees S U root i:=fun i=>by rw [hd i]
  have hp2:∀i,capDegrees S U root i≤2:=fun i=>by rw [hd i];norm_num
  have hLs:∀n i t,capLengths S U root (xs n) i t∈Icc (0:ℝ) L0:=
    fun n i t=>original_physical_lengths_box S L0 (xs n) (hbox n) _ _
  have hxp:∀ᶠn:ℕ in atTop,XR (densityY (ls n))∈Icc (0:ℝ) xCritical:=by
    filter_upwards [hlim.eventually (eventually_gt_nhds h0)] with n hn
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (ls n/2) (by positivity)).1
    rw [show 2*(ls n/2)=ls n by ring] at hh
    exact ⟨hh.1.le,hh.2.le⟩
  have hcap:=WP.V5.Stage1.CapParameter.actual_cap_value_parameter_transfer P G
    (capVertices U root).card (capDegrees S U root) hp hp2 L0 hL0
    (fun n=>capLengths S U root (xs n)) hLs (fun n=>XR (densityY (ls n))) (XR (densityY lam0))
    hxp ⟨(WP.V5.Stage1.SimpleFunctional.positive_parent_mem lam0 h0).1.le,(WP.V5.Stage1.SimpleFunctional.positive_parent_mem lam0 h0).2.le⟩ ((physical_saddle_continuousAt lam0 h0).tendsto.comp hlim)
  obtain ⟨M,_hM,hMB⟩:=cap_product_value_uniform_bound P G (capVertices U root).card
    (capDegrees S U root) hp hp2 L0 hL0
  have hcapB:∀ᶠn in atTop,
      |capProductValue P G (capVertices U root).card (capDegrees S U root)
        (capLengths S U root (xs n)) (XR (densityY (ls n)))|≤M:=by
    filter_upwards [hxp] with n hn
    have hh:=hMB _ (hLs n) _ hn
    simpa only [abs_of_nonneg hh.1] using hh.2
  obtain ⟨D,hD,hDB⟩:=boundaryFactor_product_uniform_compact_bound (S.degree root) L0
  let C:ℝ:=((XR (densityY lam0))^(((∑i∈U,d i):ℤ)-(S.degree root:ℤ)))*
    (2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
  let A:ℝ:=|C| *(rootBoxConstant P G S U h d L0+1)*D
  have hcritB:∀ᶠn in atTop,|fixedAmplitude P G S U h d root lam0 (xs n)|≤A:=by
    apply Eventually.of_forall
    intro n
    have hv:=actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 (xs n) (hbox n)
    have hvB:rootVolumeProduct P G S U h d (xs n)≤rootBoxConstant P G S U h d L0+1:=by linarith [hv.2]
    have hpB:=hDB (densityY lam0) ⟨(WP.Analysis.densityY_spec lam0 h0.le).1.1,(WP.Analysis.densityY_spec lam0 h0.le).1.2.le⟩ (physicalLengths S (xs n) root)
      (fun i=>original_physical_lengths_box S L0 (xs n) (hbox n) root i)
    unfold fixedAmplitude
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1,
      abs_of_pos (Finset.prod_pos (fun i _=>boundaryFactor_pos _ _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvB (abs_nonneg C)) hpB
      (Finset.prod_nonneg (fun i _=>(boundaryFactor_pos _ _).le))
      (mul_nonneg (abs_nonneg C) (by linarith [rootBoxConstant_nonneg P G S U h d L0]))
  have hamp:=actual_amplitude_parameter_moving P G S U h d hRoot root L0 hL0 lam0 h0 ls hlim xs hbox
  have ht:=(bdd_le_mul_tendsto_zero' M hcapB hamp).add
    (bdd_le_mul_tendsto_zero' A hcritB hcap)
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun n=>by ring)


/-- The full original model is uniformly continuous at every finite
positive density, on the entire original physical box. The model retains
all real selected root volumes, caps and original candidate branches. -/
theorem actual_model_parameter_uniform (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)(h d:Fin q→ℕ)
    (hRoot:∀i∈U,WP.Stable (h i) (S.degree i+d i))(L0:ℝ)(hL0:0≤L0)
    (lam0:ℝ)(h0:0<lam0):
    TendstoUniformlyOn (fun (lam:ℝ)(x:Fin r→ℝ)=>fixedModel P G S U h d lam x)
      (fixedModel P G S U h d lam0) (𝓝 lam0) {x|∀e,x e∈Icc (0:ℝ) L0}:=by
  apply uniform_on_of_moving
  intro ls hlim xs hbox
  have hs:=tendsto_finsetSum (leadingCandidates S U h) (fun root hr=>
    actual_candidate_parameter_moving P G S hS U hU h d hRoot root hr L0 hL0 lam0 h0 ls hlim xs hbox)
  have ht:Tendsto (fun n=>fixedModel P G S U h d (ls n) (xs n)-fixedModel P G S U h d lam0 (xs n))
      atTop (𝓝 0):=by
    have hh: Tendsto (fun n=>∑root∈leadingCandidates S U h,
        (fixedAmplitude P G S U h d root (ls n) (xs n)*
          capProductValue P G (capVertices U root).card (capDegrees S U root)
            (capLengths S U root (xs n)) (XR (densityY (ls n)))-
        fixedAmplitude P G S U h d root lam0 (xs n)*
          capProductValue P G (capVertices U root).card (capDegrees S U root)
            (capLengths S U root (xs n)) (XR (densityY lam0)))) atTop (𝓝 0):=by
      simpa only [Finset.sum_const_zero] using hs
    apply hh.congr'
    exact Eventually.of_forall (fun n=>by dsimp only;unfold fixedModel;rw [Finset.sum_sub_distrib])
  exact ht

end WP.V5.Local.FiniteParameter
