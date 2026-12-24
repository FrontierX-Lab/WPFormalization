import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.AllGenus
import Papers.WP.Proof.Local.DenseAHSecondMean.Kernel
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Support
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Model

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.FixedAHSecond
open WP WP.External WP.Critical WP.V5.Spectral WP.V5.Local
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootWeighted WP.V5.Stage1.TwoRootLeading
open WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalLeadingPair
open WP.V5.Stage1.LeadingLimit WP.V5.Stage1.LeadingCandidates WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.CompleteMean
open WP.V5.OrbitalS2 WP.V5.Local.SphereFamily WP.V5.DenseAHSecond
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 (M:HuangBorderedModuliFamily.{u,v,w} G)
variable {k1 k2:ℕ}(p:SlotPattern (k1+k2))
local notation "S2"=>twoRootSkeleton p (Equiv.refl _)

theorem actual_two_root_fixed_genus_kernel_uniform (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (g:ℕ)(W:ℝ)(hW:0≤W):
 TendstoUniformlyOn (fun m=>fun y:PositiveLengths (Fintype.card p.Edge)=>
  (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1)
   g m y.val/cuspVolume G g m)/(m:ℝ)^2)
  (fun y=>criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val)
  atTop (physicalBox (Fintype.card p.Edge) W):=by
 have ht:=WP.V5.SpherePhysical.actual_complete_kernel_all_fixed_genus_uniform P G (S2) hp (roots p)
  (Or.inr (roots_card p)) (rootProfile p g0 g1) (rootProfile p a0 a1)
  (root_profile_stable p g0 g1 a0 a1 st0 st1) (edge_cover p) g W hW
 have hsub:physicalBox (Fintype.card p.Edge) W⊆
  (Subtype.val:PositiveLengths (Fintype.card p.Edge)→(Fin (Fintype.card p.Edge)→ℝ))⁻¹'
   {x|∀e,x e∈Icc (0:ℝ) W}:=fun y hy e=>⟨(y.property e).le,hy e⟩
 simpa only [Function.comp_def,roots_card] using (ht.comp Subtype.val).mono hsub

/-- Literal critical two-root kernel is Borel, as the limit of the
actual finite same-G kernels, with no measurable selector premise. -/
theorem measurable_two_root_critical_kernel (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (g:ℕ):
 Measurable (fun y:PositiveLengths (Fintype.card p.Edge)=>
  criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val):=by
 apply measurable_of_tendsto_metrizable
  (fun m=>(measurable_jointKernel (S2) (roots p) (rootProfile p g0 g1)
    (rootProfile p a0 a1) g m).div_const _ |>.div_const _)
 apply tendsto_pi_nhds.mpr
 intro y
 let W:=∑e,y.val e
 have hW:0≤W:=Finset.sum_nonneg (fun e _=>(y.property e).le)
 have hy:y∈physicalBox (Fintype.card p.Edge) W:=fun e=>
  Finset.single_le_sum (fun j _=>(y.property j).le) (Finset.mem_univ e)
 exact (actual_two_root_fixed_genus_kernel_uniform p hp g0 g1 a0 a1 st0 st1 g W hW).tendsto_at hy

/-- Actual uniform convergence supplies a genuine bound on the complete
critical physical box; no root-product envelope is a source field. -/
theorem bounded_two_root_critical_kernel (hp:(S2).Connected)
 (g0 g1 a0 a1:ℕ)(st0:Stable g0 (a0+k1))(st1:Stable g1 (a1+k2))
 (g:ℕ)(W:ℝ)(hW:0≤W):
 ∃C:ℝ,0≤C ∧∀y∈physicalBox (Fintype.card p.Edge) W,
 |criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val|≤C:=by
 have hu:=actual_two_root_fixed_genus_kernel_uniform (G:=G) p hp g0 g1 a0 a1 st0 st1 g W hW
 obtain ⟨m,hm⟩:=eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num))
 obtain ⟨C,hC,hB⟩:=actual_two_root_kernel_bound (G:=G) p g0 g1 a0 a1 g m W
 refine ⟨C+1,by linarith,?_⟩
 intro y hy
 have herr:|criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val-
  (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) g m y.val/
   cuspVolume G g m)/(m:ℝ)^2|≤1:=by
  simpa only [Real.dist_eq] using (hm m le_rfl y hy).le
 calc
  _=|(criticalModel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) y.val-
    (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) g m y.val/
     cuspVolume G g m)/(m:ℝ)^2)+
    (jointKernel P G (S2) (roots p) (rootProfile p g0 g1) (rootProfile p a0 a1) g m y.val/
     cuspVolume G g m)/(m:ℝ)^2|:=by congr 1;ring
  _≤1+C:=(abs_add_le _ _).trans (add_le_add herr (hB y hy))
  _=C+1:=by ring

end WP.V5.FixedAHSecond
