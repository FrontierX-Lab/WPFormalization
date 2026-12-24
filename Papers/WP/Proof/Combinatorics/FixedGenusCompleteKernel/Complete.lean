import Papers.WP.Proof.Combinatorics.FixedGenusCompleteKernel.Nonleading
import Papers.WP.Proof.Combinatorics.FixedGenusLeading.Leading
import Papers.WP.Proof.Combinatorics.LeadingLimit.Complete

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedComplete
open Set Filter WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedLeading WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.LeadingLimit WP.V5.Local.SphereFamily

/-- COMPLETE original genus/cusp allocation kernel has the actual critical
model limit at EVERY fixed positive genus, uniformly on the entire physical
edge box. This includes g=genusDeficit and the w=0 profiles. -/
theorem actual_complete_kernel_fixed_genus_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (hc:U.card=1∨U.card=2)(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (g:ℕ)(hg:1≤g)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (jointKernel P G S U h d g n x/cuspVolume G g n)/(n:ℝ)^U.card)
  (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 have hl:=WP.V5.FixedLeading.actual_leading_fixed_genus_uniform P G S hS U hc h d hRoot hCover g hg L0 hL0
 have hn:=actual_nonleading_fixed_genus_uniform P G S hS U hc h d hRoot hCover g hg L0 hL0
 have ht:=hl.add hn
 have hSum:TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
   (leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/(n:ℝ)^U.card+
   (nonleadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/(n:ℝ)^U.card)
   (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
  convert ht using 1
  ext
  simp only [Pi.add_apply,add_zero]
 apply hSum.congr
 apply Eventually.of_forall
 intro n x _
 dsimp only
 rw [original_kernel_partition P G S U h d g n x]
 ring

end WP.V5.FixedComplete
