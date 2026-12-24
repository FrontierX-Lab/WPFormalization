import Papers.WP.Proof.Local.DenseAHSecondMean.Kernel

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
/-- Genuine uniform test error and absolute L1 for SAME actual AH roots,
ALL exterior genus/cusp allocations, and the literal source edge measure. -/
theorem actual_dense_second_mean_uniform (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)(T B W:ℝ)(hW:0≤W):
 let mu:=positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
 let L:=fun f:ℝ→ℝ=>fun y:PositiveLengths (Fintype.card p.Edge)=>
  actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val
 (∀f,HuangTest f T B→Integrable (L f) mu) ∧
 (∀m f,HuangTest f T B→Integrable (fun y=>actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y/(ns m:ℝ)^2) mu) ∧
 ∀eps:ℝ,0<eps→∃m0:ℕ,∀m≥m0,∀f,HuangTest f T B→
 |(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y ∂mu)/(ns m:ℝ)^2-∫y,L f y ∂mu|≤eps:=by
 dsimp only
 let mu:=positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)
 let Kn:=fun (m:ℕ)(y:PositiveLengths (Fintype.card p.Edge))=>
  (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1)
   (gs m) (ns m) y.val/cuspVolume G (gs m) (ns m))/(ns m:ℝ)^2
 let K:=fun y:PositiveLengths (Fintype.card p.Edge)=>
  criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val
 have hKn:∀m,Measurable (Kn m):=fun m=>(measurable_jointKernel (S2) (roots p)
  (rootProfile p g0 g1) (rootProfile p a0 a1) (gs m) (ns m)).div_const _ |>.div_const _
 have hK:Measurable K:=measurable_two_root_critical_kernel p hp g0 g1 a0 a1 st0 st1 gs ns hg hd
 have hLim:=actual_two_root_dense_kernel_uniform (G:=G) p hp g0 g1 a0 a1 st0 st1 gs ns hg hd W hW
 obtain ⟨C,hC,hb⟩:=actual_weighted_integral_bound M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 T B W hW
 obtain ⟨CK,hCK,hBK⟩:=bounded_two_root_critical_kernel (G:=G) p hp g0 g1 a0 a1 st0 st1 gs ns hg hd W hW
 have hiK(f:ℝ→ℝ)(hf:HuangTest f T B):=(hb f hf CK K hCK hK hBK).1
 have hiN(m:ℕ)(f:ℝ→ℝ)(hf:HuangTest f T B):
  Integrable (fun y=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Kn m y) mu:=by
  obtain ⟨D,hD,hBD⟩:=actual_two_root_kernel_bound (G:=G) p g0 g1 a0 a1 (gs m) (ns m) W
  exact (hb f hf D (Kn m) hD (hKn m) hBD).1
 refine ⟨hiK,?_,?_⟩
 · intro m f hf
   simpa only [actualDensity,Kn,mul_div_assoc] using hiN m f hf
 · intro eps heps
   let delta:=eps/(C+1)
   have hdelta:0<delta:=div_pos heps (by linarith)
   have hev:∀ᶠm in atTop,∀y∈physicalBox (Fintype.card p.Edge) W,|Kn m y-K y|<delta:=by
    simpa only [Real.dist_eq,abs_sub_comm] using (Metric.tendstoUniformlyOn_iff.mp hLim) delta hdelta
   obtain ⟨m0,hm0⟩:=eventually_atTop.mp hev
   refine ⟨m0,?_⟩
   intro m hm f hf
   have hh:=hb f hf delta (fun y=>Kn m y-K y) hdelta.le
    ((hKn m).sub hK) (fun y hy=>(hm0 m hm y hy).le)
   dsimp only at hh
   have he:(fun y:PositiveLengths (Fintype.card p.Edge)=>
    actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*(Kn m y-K y))=
    (fun y=>actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Kn m y-
     actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*K y):=by funext y;ring
   rw [he,integral_sub (hiN m f hf) (hiK f hf)] at hh
   have hEq:(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y ∂mu)/(ns m:ℝ)^2=
    ∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*Kn m y ∂mu:=by
     rw [←integral_div]
     apply integral_congr_ae
     exact Eventually.of_forall (fun y=>by dsimp [actualDensity,Kn];ring)
   rw [hEq]
   exact hh.2.trans (by
    calc
     C*delta=C*eps/(C+1):=by dsimp [delta];ring
     _≤eps:=(div_le_iff₀ (by linarith:0<C+1)).mpr (by nlinarith))


include W0 Slices N in
/-- SAME actual two-root complete AH density in source n² normalization,
with genuine full-positive-orthant L1 and the literal critical model. -/
theorem actual_full_dense_second_mean_tendsto (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B):
 Tendsto (fun m=>(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y
  ∂positiveLengthMeasure)/(ns m:ℝ)^2) atTop
 (𝓝 (∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
   criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val
   ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T)))):=by
 have he:=actual_dense_second_mean_uniform M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1
  gs ns hg hd T B (2*T) (by have hT:=hf.1;positivity)
 have ht:Tendsto (fun m=>(∫y,actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m) y
  ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T)))/(ns m:ℝ)^2) atTop
  (𝓝 (∫y,actualRootWeight M p g0 g1 a0 a1 st0 st1 f T y*(∏e,y.val e)*
    criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val
    ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) (2*T)))):=by
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨m0,hm0⟩:=he.2.2 (eps/2) (by positivity)
  exact ⟨m0,fun m hm=>by simpa only [Real.dist_eq] using lt_of_le_of_lt (hm0 m hm f hf) (by linarith)⟩
 apply ht.congr'
 exact Eventually.of_forall (fun m=>congrArg (fun z:ℝ=>z/(ns m:ℝ)^2)
  (actual_density_box_eq_full M p W0 Slices N g0 g1 a0 a1 st0 st1 hk0 hk1 f T B hf (gs m) (ns m)))

include W0 Slices N in
/-- Genuine undivided actual density L1, before all Huang tests, follows
from the normalized estimate and actual eventual n>0. -/
theorem eventually_dense_second_density_integrable (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))(hk0:1≤k1)(hk1:1≤k2)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)(T B W:ℝ)(hW:0≤W):
 ∀ᶠm in atTop,∀f:ℝ→ℝ,HuangTest f T B→
 Integrable (actualDensity M p g0 g1 a0 a1 st0 st1 f T (gs m) (ns m))
  (positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) W)):=by
 have he:=actual_dense_second_mean_uniform M p W0 Slices N hp g0 g1 a0 a1 st0 st1 hk0 hk1 gs ns hg hd T B W hW
 filter_upwards [hd.eventually (eventually_gt_atTop (0:ℝ))] with m hm
 intro f hf
 have hn:(ns m:ℝ)≠0:=fun hz=>by simp only [hz,zero_div,lt_self_iff_false] at hm
 have hi:=(he.2.1 m f hf).const_mul ((ns m:ℝ)^2)
 convert hi using 1
 funext y
 field_simp

end WP.V5.DenseAHSecond
