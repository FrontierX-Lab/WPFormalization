import Papers.WP.Proof.Local.SphereFamilyEndpoint.Cap
import Papers.WP.Proof.Combinatorics.LeadingLimit.Model

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.Local.SphereFamily
open Set Filter WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.LeadingCandidates WP.V5.Stage1.LeadingCompact
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.RootedGenus
open WP.V5.Stage1.ProfilePower WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.ActualBoundaryGraph
variable {r q:ℕ}

/-- The original selected-volume amplitude at the physical critical
parameters xc,Y0. No source slot, factorial or physical label is changed. -/
def criticalAmplitude (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)(root:Fin q)(x:Fin r→ℝ):ℝ:=
  ((xCritical^(((∑i∈U,d i):ℤ)-(S.degree root:ℤ)))*
    (2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*
      (∏i,boundaryFactor y₀ (physicalLengths S x root i))

/-- The same finite original root-candidate model with actual critical
cap values, all evaluated at xc and Y0. -/
def criticalModel (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)(x:Fin r→ℝ):ℝ:=
  ∑root∈leadingCandidates S U h,criticalAmplitude P G S U h d root x*
    capProductValue P G (capVertices U root).card (capDegrees S U root)
      (capLengths S U root x) xCritical

private lemma uniform_moving_sample {T:Type*}(f:ℝ→T→ℝ)(g:T→ℝ)(A:Set T)
    (hu:TendstoUniformlyOn f g atTop A)(ls:ℕ→ℝ)(hTop:Tendsto ls atTop atTop)
    (xs:ℕ→T)(hx:∀n,xs n∈A):
    Tendsto (fun n=>f (ls n) (xs n)-g (xs n)) atTop (𝓝 0):=by
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [hTop.eventually (Metric.tendstoUniformlyOn_iff.mp hu eps heps)] with n hn
  simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hn (xs n) (hx n)

/-- Real moving-length convergence of the actual SAME amplitude. The
original root WP volume need not converge: its proved box bound suffices. -/
theorem actual_amplitude_infinity_moving (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)
    (hRoot:∀i∈U,WP.Stable (h i) (S.degree i+d i))
    (root:Fin q)(L0:ℝ)(hL0:0≤L0)(ls:ℕ→ℝ)(hTop:Tendsto ls atTop atTop)
    (xs:ℕ→Fin r→ℝ)(hbox:∀n e,xs n e∈Icc (0:ℝ) L0):
    Tendsto (fun n=>fixedAmplitude P G S U h d root (ls n) (xs n)-
      criticalAmplitude P G S U h d root (xs n)) atTop (𝓝 0):=by
  let s:ℤ:=((∑i∈U,d i):ℤ)-(S.degree root:ℤ)
  let Q:ℝ:=(2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
  have hQ:0<Q:=by dsimp only [Q];positivity
  have hp: Tendsto (fun n=>XR (densityY (ls n))^s) atTop (𝓝 (xCritical^s)):=
    (physical_saddle_tendsto_critical.comp hTop).zpow₀ s (Or.inl WP.Analysis.xCritical_pos_parameter.ne')
  have hpd:Tendsto (fun n=>XR (densityY (ls n))^s-xCritical^s) atTop (𝓝 0):=by
    simpa only [sub_self] using hp.sub_const (xCritical^s)
  have hLs:∀n i,physicalLengths S (xs n) root i∈Icc (0:ℝ) L0:=
    fun n i=>original_physical_lengths_box S L0 (xs n) (hbox n) root i
  have hbd:=uniform_moving_sample _ _ _ (boundary_product_infinity_uniform (S.degree root) L0)
    ls hTop (fun n=>physicalLengths S (xs n) root) hLs
  obtain ⟨B,hB,hBound⟩:=boundaryFactor_product_uniform_compact_bound (S.degree root) L0
  have hb:∀ᶠn in atTop,|∏i,boundaryFactor (densityY (ls n)) (physicalLengths S (xs n) root i)|≤B:=by
    filter_upwards [hTop.eventually_ge_atTop (0:ℝ)] with n hn
    have hY:densityY (ls n)∈Icc (0:ℝ) y₀:=by
      have hh:=(WP.Analysis.densityY_spec (ls n) hn).1
      exact ⟨hh.1,hh.2.le⟩
    rw [abs_of_pos (Finset.prod_pos (fun i _=>boundaryFactor_pos _ _))]
    exact hBound _ hY _ (hLs n)
  have hi:=(bdd_le_mul_tendsto_zero' B hb hpd).add (hbd.const_mul (xCritical^s))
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
  exact Eventually.of_forall (fun n=>by dsimp only [fixedAmplitude,criticalAmplitude,s,Q];ring)

/-- Each original candidate has its actual critical cap/root limit,
uniformly against arbitrary moving physical lengths in the original box. -/
theorem actual_candidate_infinity_moving (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)(h d:Fin q→ℕ)
    (hRoot:∀i∈U,WP.Stable (h i) (S.degree i+d i))
    (root:Fin q)(hr:root∈leadingCandidates S U h)
    (L0:ℝ)(hL0:0≤L0)(ls:ℕ→ℝ)(hTop:Tendsto ls atTop atTop)
    (xs:ℕ→Fin r→ℝ)(hbox:∀n e,xs n e∈Icc (0:ℝ) L0):
    Tendsto (fun n=>fixedAmplitude P G S U h d root (ls n) (xs n)*
        capProductValue P G (capVertices U root).card (capDegrees S U root)
          (capLengths S U root (xs n)) (XR (densityY (ls n)))-
      criticalAmplitude P G S U h d root (xs n)*
        capProductValue P G (capVertices U root).card (capDegrees S U root)
          (capLengths S U root (xs n)) xCritical) atTop (𝓝 0):=by
  have hd:=candidate_cap_degrees_one S hS U hU h root hr
  have hp:∀i,1≤capDegrees S U root i:=fun i=>by rw [hd i]
  have hp2:∀i,capDegrees S U root i≤2:=fun i=>by rw [hd i];norm_num
  have hLs:∀n i t,capLengths S U root (xs n) i t∈Icc (0:ℝ) L0:=
    fun n i t=>original_physical_lengths_box S L0 (xs n) (hbox n) _ _
  have hxp:∀ᶠn:ℕ in atTop,XR (densityY (ls n))∈Icc (0:ℝ) xCritical:=by
    filter_upwards [hTop.eventually_gt_atTop (0:ℝ)] with n hn
    have hh:=(WP.Analysis.physicalDensitySaddle_spec (ls n/2) (by positivity)).1
    rw [show 2*(ls n/2)=ls n by ring] at hh
    exact ⟨hh.1.le,hh.2.le⟩
  have hcap:=WP.V5.Stage1.CapParameter.actual_cap_value_parameter_transfer P G
    (capVertices U root).card (capDegrees S U root) hp hp2 L0 hL0
    (fun n=>capLengths S U root (xs n)) hLs (fun n=>XR (densityY (ls n))) xCritical
    hxp ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩ (physical_saddle_tendsto_critical.comp hTop)
  obtain ⟨M,_hM,hMB⟩:=cap_product_value_uniform_bound P G (capVertices U root).card
    (capDegrees S U root) hp hp2 L0 hL0
  have hcapB:∀ᶠn in atTop,
      |capProductValue P G (capVertices U root).card (capDegrees S U root)
        (capLengths S U root (xs n)) (XR (densityY (ls n)))|≤M:=by
    filter_upwards [hxp] with n hn
    have hh:=hMB _ (hLs n) _ hn
    simpa only [abs_of_nonneg hh.1] using hh.2
  obtain ⟨D,hD,hDB⟩:=boundaryFactor_product_uniform_compact_bound (S.degree root) L0
  let C:ℝ:=(xCritical^(((∑i∈U,d i):ℤ)-(S.degree root:ℤ)))*
    (2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
  let A:ℝ:=|C| *(rootBoxConstant P G S U h d L0+1)*D
  have hcritB:∀ᶠn in atTop,|criticalAmplitude P G S U h d root (xs n)|≤A:=by
    apply Eventually.of_forall
    intro n
    have hv:=actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 (xs n) (hbox n)
    have hvB:rootVolumeProduct P G S U h d (xs n)≤rootBoxConstant P G S U h d L0+1:=by linarith [hv.2]
    have hpB:=hDB y₀ ⟨WP.y₀_pos.le,le_rfl⟩ (physicalLengths S (xs n) root)
      (fun i=>original_physical_lengths_box S L0 (xs n) (hbox n) root i)
    unfold criticalAmplitude
    rw [abs_mul,abs_mul,abs_of_nonneg hv.1,
      abs_of_pos (Finset.prod_pos (fun i _=>boundaryFactor_pos _ _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hvB (abs_nonneg C)) hpB
      (Finset.prod_nonneg (fun i _=>(boundaryFactor_pos _ _).le))
      (mul_nonneg (abs_nonneg C) (by linarith [rootBoxConstant_nonneg P G S U h d L0]))
  have hamp:=actual_amplitude_infinity_moving P G S U h d hRoot root L0 hL0 ls hTop xs hbox
  have ht:=(bdd_le_mul_tendsto_zero' M hcapB hamp).add
    (bdd_le_mul_tendsto_zero' A hcritB hcap)
  simp only [add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall (fun n=>by ring)

/-- The full ORIGINAL fixed model converges uniformly to the actual
critical parameter model, on the entire physical box. -/
theorem actual_model_infinity_uniform (P:WP.PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
    (S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)(h d:Fin q→ℕ)
    (hRoot:∀i∈U,WP.Stable (h i) (S.degree i+d i))(L0:ℝ)(hL0:0≤L0):
    TendstoUniformlyOn (fun (lam:ℝ) (x:Fin r→ℝ)=>fixedModel P G S U h d lam x)
      (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  by_contra hbad
  have hex:∀A:ℝ,∃lam:ℝ,A≤lam ∧∃x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) L0) ∧
      eps≤dist (criticalModel P G S U h d x) (fixedModel P G S U h d lam x):=by
    simpa only [Filter.eventually_atTop,not_exists,not_forall,not_lt,not_and,exists_prop,
      Set.mem_ofPred_eq] using hbad
  choose ls hls xs hxs herr using fun n:ℕ=>hex (n:ℝ)
  have hTop:Tendsto ls atTop atTop:=tendsto_atTop_mono hls tendsto_natCast_atTop_atTop
  have hs:=tendsto_finsetSum (leadingCandidates S U h) (fun root hr=>
    actual_candidate_infinity_moving P G S hS U hU h d hRoot root hr L0 hL0 ls hTop xs hxs)
  have ht:Tendsto (fun n=>fixedModel P G S U h d (ls n) (xs n)-criticalModel P G S U h d (xs n))
      atTop (𝓝 0):=by
    have hh: Tendsto (fun n=>∑root∈leadingCandidates S U h,
        (fixedAmplitude P G S U h d root (ls n) (xs n)*
          capProductValue P G (capVertices U root).card (capDegrees S U root)
            (capLengths S U root (xs n)) (XR (densityY (ls n)))-
        criticalAmplitude P G S U h d root (xs n)*
          capProductValue P G (capVertices U root).card (capDegrees S U root)
            (capLengths S U root (xs n)) xCritical)) atTop (𝓝 0):=by
      simpa only [Finset.sum_const_zero] using hs
    apply hh.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    unfold fixedModel criticalModel
    rw [Finset.sum_sub_distrib]
  obtain ⟨n,hn⟩:=(Metric.tendsto_nhds.mp ht eps heps).exists
  exact (not_lt_of_ge (herr n)) (by simpa only [Real.dist_eq,sub_zero,abs_sub_comm] using hn)

end WP.V5.Local.SphereFamily
