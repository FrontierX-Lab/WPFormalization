import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.OneRoot
import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.TwoRoot
import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.Seam

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.SpherePhysical
open Set Filter WP WP.External WP.Critical WP.V5.Stage1
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.CarrierCut
open WP.V5.SphereProfile WP.V5.Local.SphereFamily

/-- COMPLETE original genus-zero joint kernel has the SAME critical model
limit, in source n^c scale, uniformly on the ENTIRE physical edge box.
ALL original genus/cusp assignments, inherited labels/factorials, physical
slots and actual WP volumes are retained. Sphere compatibility and all
three configurations are proved internally; they are not added premises. -/
theorem actual_complete_kernel_sphere_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (hc:U.card=1∨U.card=2)(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (jointKernel P G S U h d 0 n x/cuspVolume G 0 n)/(n:ℝ)^U.card)
  (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 have hU:U.Nonempty:=Finset.card_pos.mp (show 0<U.card by omega)
 by_cases hOK:(∀i∈U,h i=0)∧r+1=q
 · rcases hc with hOne|hTwo
   · exact actual_sphere_one_root_uniform P G S hS U hOne h d hOK.1 hOK.2 hRoot hCover L0 hL0
   · by_cases hSigma:(S.emptyCuspData.internalEdges U).card=0
     · exact actual_sphere_two_root_no_seam_uniform P G S hS U hTwo h d hOK.1 hOK.2
        hRoot hCover hSigma L0 hL0
     · have hCounts:=actual_sphere_profile_counts S hS U (Or.inr hTwo) hCover hOK.2
       change (stableOutside S U (fun _=>0)).card=0∧
        (twoCaps S U (fun _=>0)).card+(S.emptyCuspData.internalEdges U).card+1=U.card at hCounts
       have hSigmaOne:(S.emptyCuspData.internalEdges U).card=1:=by omega
       exact actual_sphere_two_root_seam_uniform P G S hS U hTwo h d hOK.1 hOK.2
        hRoot hCover hSigmaOne L0 hL0
 · apply Metric.tendstoUniformlyOn_iff.mpr
   intro eps heps
   apply Eventually.of_forall
   intro n x _
   rw [actual_sphere_joint_kernel P G S hS U h d n x,ite_eq_right hOK,zero_div,zero_div,
    critical_model_zero_of_sphere_incompatible P G S hS U hU h d hCover hOK x]
   simpa only [dist_self] using heps

end WP.V5.SpherePhysical
