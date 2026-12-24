import Papers.WP.Proof.Local.ActualCompleteKernelMean.Bound

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.CompleteMean
open WP.External WP.Critical WP.V5.Local WP.V5.Stage1.RootedGenus WP.V5.Stage1.LeadingLimit
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{k:ℕ}(p:SlotPattern k)

/-- The actual full limiting density is bounded on each original compact
physical box. This is proved from genuine convergence and one finite kernel. -/
theorem bounded_original_fixedModel (h a:ℕ)(st:WP.Stable h (a+k))
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)(lam:ℝ)(hlam:0<lam)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam))(W:ℝ)(hW:0≤W):
 ∃C:ℝ,0≤C ∧∀y:PositiveLengths (Fintype.card p.Edge),y∈physicalBox (Fintype.card p.Edge) W→
 |fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val|≤C:=by
 let Kn:=fun (m:ℕ) (y:PositiveLengths (Fintype.card p.Edge))=>
  (jointKernel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs m) (ns m) y.val/
   cuspVolume G (gs m) (ns m))/(ns m:ℝ)
 let K:=fun y:PositiveLengths (Fintype.card p.Edge)=>
  fixedModel P G (skeleton p) {root p} (fun _=>h) (fun _=>a) lam y.val
 have ht:TendstoUniformlyOn Kn K atTop (physicalBox (Fintype.card p.Edge) W):=
  original_numeric_kernel_uniform p h a st gs ns hg lam hlam hd W hW
 have hev:∀ᶠm in atTop,∀y∈physicalBox (Fintype.card p.Edge) W,|Kn m y-K y|<1:=by
  simpa only [Real.dist_eq,abs_sub_comm] using (Metric.tendstoUniformlyOn_iff.mp ht) 1 zero_lt_one
 obtain ⟨N,hN⟩:=eventually_atTop.mp hev
 obtain ⟨C,hC,hBound⟩:=bounded_jointKernel_on_box (G:=G) (skeleton p) {root p} (fun _=>h) (fun _=>a) (gs N) (ns N) W
 refine ⟨C+1,by linarith,?_⟩
 intro y hy
 have hd':|K y-Kn N y|≤1:=by simpa only [abs_sub_comm] using (hN N le_rfl y hy).le
 have hb:|Kn N y|≤C:=hBound y hy
 calc
  |K y|=|(K y-Kn N y)+Kn N y|:=by congr 1;ring
  _≤|K y-Kn N y|+|Kn N y|:=abs_add_le _ _
  _≤1+C:=add_le_add hd' hb
  _=C+1:=by ring

end WP.V5.CompleteMean
