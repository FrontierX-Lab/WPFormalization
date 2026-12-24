import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.Source
import Papers.WP.Proof.Combinatorics.FixedGenusCompleteKernel.Complete

noncomputable section
set_option autoImplicit false
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.SpherePhysical
open Set Filter WP WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Local.SphereFamily

/-- COMPLETE original allocation kernel at EVERY fixed genus, including
zero. The source normalization, SAME criticalModel and whole physical box
are identical in both proved branches. No genus-growth premise occurs. -/
theorem actual_complete_kernel_all_fixed_genus_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (hc:U.card=1∨U.card=2)(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (g:ℕ)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (jointKernel P G S U h d g n x/cuspVolume G g n)/(n:ℝ)^U.card)
  (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 cases g with
 | zero=>exact actual_complete_kernel_sphere_uniform P G S hS U hc h d hRoot hCover L0 hL0
 | succ g=>
   exact WP.V5.FixedComplete.actual_complete_kernel_fixed_genus_uniform
    P G S hS U hc h d hRoot hCover (g+1) (Nat.succ_pos g) L0 hL0

end WP.V5.SpherePhysical
