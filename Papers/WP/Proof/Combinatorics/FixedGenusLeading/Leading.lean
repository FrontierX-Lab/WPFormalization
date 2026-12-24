import Papers.WP.Proof.Combinatorics.FixedGenusLeading.Candidate

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedLeading
open Set Filter WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.RootedLeading WP.V5.Local.SphereFamily

/-- The original complete leading kernel has the SAME critical model
limit in source n^c normalization at EVERY fixed positive genus. All
original root candidates and complete labelled cusp sums are retained. -/
theorem actual_leading_fixed_genus_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (hc:U.card=1∨U.card=2)(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (g:ℕ)(hg:1≤g)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (leadingKernel (G:=G) S U h d x (g:=g) (n:=n)/cuspVolume G g n)/(n:ℝ)^U.card)
  (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 have hSum:∀t:Finset (Fin q),t⊆leadingCandidates S U h→
  TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
   ∑root∈t,(rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n)/(n:ℝ)^U.card)
   (fun x=>∑root∈t,criticalAmplitude P G S U h d root x*
    WP.V5.Stage1.ActualBoundaryGraph.capProductValue P G
     (capVertices U root).card (capDegrees S U root) (capLengths S U root x) xCritical)
   atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
  intro t
  induction t using Finset.induction_on with
  | empty=>
   intro _
   apply Metric.tendstoUniformlyOn_iff.mpr
   intro eps heps
   exact Eventually.of_forall (fun _ _ _=>by simpa only [Finset.sum_empty,dist_self] using heps)
  | @insert root t hrt ih=>
   intro hsub
   have hr:root∈leadingCandidates S U h:=hsub (Finset.mem_insert_self _ _)
   have ht:=ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
   have hh:=(actual_candidate_fixed_genus_uniform P G S hS U hc h d hRoot hCover root hr g hg L0 hL0).add ht
   convert hh using 1 <;> ext <;> simp only [Finset.sum_insert hrt,Pi.add_apply]
 have hAll:=hSum (leadingCandidates S U h) (Finset.Subset.refl _)
 change TendstoUniformlyOn _ (criticalModel P G S U h d) _ _ at hAll
 apply hAll.congr
 apply Eventually.of_forall
 intro n x _
 dsimp only
 rw [leading_kernel_candidate_sum P G S hS U (Finset.card_pos.mp (by omega)) h d hCover g n hg x,
  Finset.sum_div,Finset.sum_div]

end WP.V5.FixedLeading
