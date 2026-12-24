import Papers.WP.Proof.Local.DenseAHPatternMean.Kernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators Classical Topology
universe u v w
namespace WP.V5.DenseAHMean
open Set Filter MeasureTheory WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.SourceSlotRealization
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex WP.V5.OuterAssembly WP.V5.CompleteMean
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily
open WP.V5.NonsimplePatternMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (M:HuangBorderedModuliFamily.{u,v,w} G)(N:NativeBorderedFamilySource S M)

include W0 S N in
/-- Actual SAME-M AH compact-box integral at the dense endpoint. Both
finite-parent and critical integrability are proved; the error threshold
precedes ALL Huang tests with the prescribed support and absolute bound. -/
theorem actual_pattern_n_mean_uniform_dense {k:ℕ}(p:SlotPattern k)(h a:ℕ)(st:WP.Stable h (a+k))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop)
 (T B W:ℝ)(hT:0≤T)(hB:0≤B)(hW:0≤W):
 let mu:=orderedLengthMeasure (Fintype.card p.Edge) W
 let L:=fun f:ℝ→ℝ=>fun y:PositiveLengths (Fintype.card p.Edge)=>
   patternAverage M p h a st f T y*(∏e,y.val e)*
    criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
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
  criticalModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) y.val
 have hKn:∀m,Measurable (Kn m):=fun m=>
  (measurable_jointKernel (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m)).div_const _ |>.div_const _
 have hK:Measurable K:=measurable_actual_critical_pattern_model (G:=G) p h a st
 have hLim:=actual_pattern_dense_kernel_uniform (G:=G) p h a st gs ns hg hd W hW
 obtain ⟨C,hC,hBound⟩:=actual_pattern_integral_bound W0 S M N
 obtain ⟨CK,hCK,hBK⟩:=bounded_actual_critical_pattern_model (G:=G) p h a st W hW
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

end WP.V5.DenseAHMean
