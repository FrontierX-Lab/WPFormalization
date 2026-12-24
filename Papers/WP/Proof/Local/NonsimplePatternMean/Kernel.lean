import Papers.WP.Proof.Local.NonsimplePatternMean.Source
import Papers.WP.Proof.Local.OriginalLeadingPattern.Kernel

/-! Genuine fixed-pattern AH first mean on a physical length box. The full
actual genus/cusp kernel is used, including nonleading allocations. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.NonsimplePatternMean
open WP.Critical
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.GenuineChildCut WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource S M)

/-- Exact complete-kernel density with the actual normalized AH root
average and ONE independent-edge Jacobian. No tuple fibre is substituted. -/
def patternDensity {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (f:ℝ→ℝ)(T:ℝ)(g n:ℕ)(y:PositiveLengths (Fintype.card p.Edge)):ℝ:=
 patternAverage M p h a st f T y*(∏e,y.val e)*
  (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val/cuspVolume G g n)

set_option maxHeartbeats 100000 in
private theorem bounded_actual_kernel (r q:ℕ) (D:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)(g n:ℕ)(W:ℝ):
 ∃C:ℝ,0≤C ∧∀y:PositiveLengths r,y∈physicalBox r W→
 |jointKernel P G D U h d g n y.val/cuspVolume G g n|≤C:=by
 let Q:(Fin r→ℝ)→ℝ:=fun x=>
  ∑gen∈completeGenusFamily r U h g,∑sigma:Fin n→Fin q,
   if ((∀c,WP.Stable ((D.cutData gen sigma).genus c) ((D.cutData gen sigma).boundaryCount c)) ∧
     (∀i∈U,cutCuspHistogram sigma i=d i))
   then ∏c:Fin (D.cutData gen sigma).components,
    WP.boundaryVolumeModel P ((D.cutData gen sigma).genus c)
      ((D.cutData gen sigma).boundaryCount c) ((D.cutData gen sigma).boundaryLengths x c)
   else 0
 have hQ:Continuous Q:=by
  dsimp only [Q]
  apply continuous_finsetSum
  intro gen _hgen
  apply continuous_finsetSum
  intro sigma _hsigma
  split_ifs
  · apply continuous_finsetProd
    intro c _hc
    have hp:Continuous (fun L:Fin ((D.cutData gen sigma).boundaryCount c)→ℝ=>
     WP.boundaryVolumeModel P ((D.cutData gen sigma).genus c) ((D.cutData gen sigma).boundaryCount c) L):=by
      unfold WP.boundaryVolumeModel
      fun_prop
    exact hp.comp (continuous_cut_boundaryLengths (D.cutData gen sigma) c)
  · exact continuous_const
 have he(y:PositiveLengths r):Q y.val=jointKernel P G D U h d g n y.val:=by
  dsimp only [Q]
  unfold jointKernel rootCuspKernel
  apply Finset.sum_congr rfl
  intro gen _hgen
  apply Finset.sum_congr rfl
  intro sigma _hsigma
  split_ifs with hh
  · unfold MulticurveCutData.volumeProduct
    apply Finset.prod_congr rfl
    intro c _hc
    exact (WP.Geometry.wpVolume_eq_boundaryVolumeModel P G ((D.cutData gen sigma).genus c)
     ((D.cutData gen sigma).boundaryCount c) _ (hh.1 c)
     (positive_cut_boundaryLengths (D.cutData gen sigma) y c)).symm
  · rfl
 have hcont:Continuous (fun x:Fin r→ℝ=>|Q x/cuspVolume G g n|):=
  (hQ.div_const _).abs
 obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image hcont.continuousOn
 refine ⟨max C 0,le_max_right _ _,?_⟩
 intro y hy
 have hy':y.val∈Icc (fun _:Fin r=>(0:ℝ)) (fun _=>W):=⟨fun e=>(y.property e).le,hy⟩
 have hh:=hC (Set.mem_image_of_mem (fun x:Fin r→ℝ=>|Q x/cuspVolume G g n|) hy')
 rw [he y] at hh
 exact hh.trans (le_max_left _ _)


include W0 S N in
/-- The undivided actual AH density is absolutely integrable for EVERY
finite parent, including n=0. This uses the actual finite WP polynomial,
not a vanishing quotient or a default Bochner integral value. -/
theorem actual_pattern_density_integrable {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0≤W)(g n:ℕ):
 Integrable (patternDensity M p h a st f T g n)
  (orderedLengthMeasure (Fintype.card p.Edge) W):=by
 obtain ⟨K,_hK,hb⟩:=actual_pattern_integral_bound W0 S M N
 obtain ⟨C,hC,hBound⟩:=bounded_actual_kernel (G:=G) (Fintype.card p.Edge) (Fintype.card (Vertex p)) (skeleton p) {root p}
  (fun _=>h) (fun _=>a) g n W
 have hi:=(hb p h a st f T B hf W hW C
  (fun y:PositiveLengths (Fintype.card p.Edge)=>
   jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) g n y.val/cuspVolume G g n) hC
  ((measurable_jointKernel (skeleton p) {root p} (fun _=>h) (fun _=>a) g n).div_const _)
  hBound).1
 exact hi

include W0 S N in
/-- Uniform before ALL Huang tests with the fixed support and bound.
Absolute integrability is proved for every finite parent and for the
limit. No global ambient-carrier recording assertion is included. -/
theorem actual_pattern_n_mean_uniform {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (T B W:ℝ)(hT:0≤T)(hB:0≤B)(hW:0≤W):
 let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
 let L:=fun f:ℝ→ℝ=>fun y:PositiveLengths (Fintype.card p.Edge)=>
   patternAverage M p h a st f T y*(∏e,y.val e)*
    fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
 (∀f,HuangTest f T B→Integrable (L f) mu) ∧
 (∀m f,HuangTest f T B→Integrable (fun y=>patternDensity M p h a st f T (gs m) (ns m) y/(ns m:ℝ)) mu) ∧
 ∀eps:ℝ,0<eps→∃m0:ℕ,∀m≥m0,∀f,HuangTest f T B→
  |(∫y,patternDensity M p h a st f T (gs m) (ns m) y ∂mu)/(ns m:ℝ)-∫y,L f y ∂mu|≤eps:=by
 dsimp only
 let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
 let Kn:=fun (m:ℕ) (y:PositiveLengths (Fintype.card p.Edge))=>
  (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m) y.val/
   cuspVolume G (gs m) (ns m))/(ns m:ℝ)
 let K:=fun y:PositiveLengths (Fintype.card p.Edge)=>
  fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
 have hKn:∀m,Measurable (Kn m):=fun m=>
  (measurable_jointKernel (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m)).div_const _ |>.div_const _
 have hK:Measurable K:=measurable_original_fixedModel p h a st gs ns hg lam hlam hd
 have hLim:=original_numeric_kernel_uniform (G:=G) p h a st gs ns hg lam hlam hd W hW
 obtain ⟨C,hC,hBound⟩:=actual_pattern_integral_bound W0 S M N
 obtain ⟨CK,hCK,hBK⟩:=bounded_original_fixedModel p h a st gs ns hg lam hlam hd W hW
 have hiK (f:ℝ→ℝ)(hf:HuangTest f T B):=
  (hBound p h a st f T B hf W hW CK K hCK hK hBK).1
 have hiN (m:ℕ)(f:ℝ→ℝ)(hf:HuangTest f T B):
  Integrable (fun y:PositiveLengths (Fintype.card p.Edge)=>
    patternAverage M p h a st f T y*(∏e,y.val e)*Kn m y) mu:=by
  obtain ⟨D,hD,hBD⟩:=bounded_jointKernel_on_box (G:=G) (skeleton p) {root p}
   (fun _=>h) (fun _=>a) (gs m) (ns m) W
  exact (hBound p h a st f T B hf W hW D (Kn m) hD (hKn m) hBD).1
 refine ⟨hiK,?_,?_⟩
 · intro m f hf
   simpa only [patternDensity,Kn,mul_div_assoc] using hiN m f hf
 · let D:=C*(carrierComplexity h a k:ℝ)*(1+T)*Real.exp T*B*
    W^(Fintype.card p.Edge)*mu.real univ
   have hD:0≤D:=by dsimp [D];positivity
   intro eps heps
   let delta:=eps/(D+1)
   have hdelta:0<delta:=div_pos heps (by linarith)
   have hev:∀ᶠm in atTop,∀y∈physicalBox (Fintype.card p.Edge) W,|Kn m y-K y|<delta:=by
    simpa only [Real.dist_eq,abs_sub_comm] using
     (Metric.tendstoUniformlyOn_iff.mp hLim) delta hdelta
   obtain ⟨m0,hm0⟩:=eventually_atTop.mp hev
   refine ⟨m0,?_⟩
   intro m hm f hf
   have hdiff:=hBound p h a st f T B hf W hW delta (fun y=>Kn m y-K y) hdelta.le
    ((hKn m).sub hK) (fun y hy=>(hm0 m hm y hy).le)
   have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
     patternAverage M p h a st f T y*(∏e,y.val e)*(Kn m y-K y))=
    (fun y=>patternAverage M p h a st f T y*(∏e,y.val e)*Kn m y-
     patternAverage M p h a st f T y*(∏e,y.val e)*K y):=by funext y;ring
   rw [he,integral_sub (hiN m f hf) (hiK f hf)] at hdiff
   have heI:(∫y,patternDensity M p h a st f T (gs m) (ns m) y ∂mu)/(ns m:ℝ)=
    ∫y,patternAverage M p h a st f T y*(∏e,y.val e)*Kn m y ∂mu:=by
     rw [←integral_div]
     apply integral_congr_ae
     exact Eventually.of_forall (fun y=>by dsimp [patternDensity,Kn];ring)
   rw [heI]
   exact hdiff.2.trans (by
    change _≤eps
    calc
     _=D*delta:=by dsimp [D];ring
     _=D*eps/(D+1):=by dsimp [delta];ring
     _≤eps:=(div_le_iff₀ (by linarith:0<D+1)).mpr (by nlinarith))

include W0 S N in
/-- The original orbital normalization is g^{-1}; its fixed-pattern
limit has coefficient lambda, with no area-normalization denominator.
The n=0 division is used only as a total expression and eliminated
EVENTUALLY using the true positive density hypothesis. -/
theorem actual_pattern_g_mean_tendsto {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0≤W):
 Tendsto (fun m=>(∫y,patternDensity M p h a st f T (gs m) (ns m) y
   ∂orderedLengthMeasure (Fintype.card p.Edge) W)/(gs m:ℝ)) atTop
  (𝓝 (lam*∫y,patternAverage M p h a st f T y*(∏e,y.val e)*
    fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
    ∂orderedLengthMeasure (Fintype.card p.Edge) W)):=by
 have hmean:=actual_pattern_n_mean_uniform W0 S M N p h a st gs ns hg lam hlam hd
  T B W hf.1 hf.2.1 hW
 have hn:Tendsto (fun m=>(∫y,patternDensity M p h a st f T (gs m) (ns m) y
   ∂orderedLengthMeasure (Fintype.card p.Edge) W)/(ns m:ℝ)) atTop
  (𝓝 (∫y,patternAverage M p h a st f T y*(∏e,y.val e)*
    fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
    ∂orderedLengthMeasure (Fintype.card p.Edge) W)):=by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨m0,hm0⟩:=hmean.2.2 (eps/2) (by positivity)
  exact ⟨m0,fun m hm=>by simpa only [Real.dist_eq] using lt_of_le_of_lt (hm0 m hm f hf) (by linarith)⟩
 apply (hd.mul hn).congr'
 have hev:∀ᶠm in atTop,(ns m:ℝ)≠0:=by
  filter_upwards [hd.eventually (eventually_ne_nhds hlam.ne')] with m hm
  exact fun he=>hm (by rw [he,zero_div])
 filter_upwards [hev] with m hm
 field_simp

include W0 S N in
/-- Every nonleading original pattern has a genuinely vanishing actual
AH first mean. Its zero model is proved from the source classification. -/
theorem actual_nonleading_pattern_mean {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (hn:¬(h=0 ∧ p.pairs=∅ ∧ ∀b∈p.blocks,b.card=1))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))
 (f:ℝ→ℝ)(T B W:ℝ)(hf:HuangTest f T B)(hW:0≤W):
 Tendsto (fun m=>(∫y,patternDensity M p h a st f T (gs m) (ns m) y
   ∂orderedLengthMeasure (Fintype.card p.Edge) W)/(gs m:ℝ)) atTop (𝓝 (0:ℝ)):=by
 have ht:=actual_pattern_g_mean_tendsto W0 S M N p h a st gs ns hg lam hlam hd f T B W hf hW
 simpa only [WP.V5.OriginalLeadingPattern.original_fixed_model_zero p h a hn,
  mul_zero,integral_zero] using ht

end WP.V5.NonsimplePatternMean
