import Papers.WP.Proof.Combinatorics.FixedGenusLeading.Identity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.FixedLeading
open Set Filter WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ProfilePower WP.V5.Local.SphereFamily WP.V5.FixedGenusCap

/-- Each ORIGINAL leading candidate has its actual critical limit at every
fixed positive genus, uniformly on the complete physical box. The selected
root volume remains at the same physical boundary lengths. -/
theorem actual_candidate_fixed_genus_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))
 (hc:U.card=1∨U.card=2)(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (root:Fin q)(hr:root∈leadingCandidates S U h)
 (g:ℕ)(hg:1≤g)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (rootCuspKernel P G S U d (parentGenus root g) n x/cuspVolume G g n)/(n:ℝ)^U.card)
  (fun x=>criticalAmplitude P G S U h d root x*
    capProductValue P G (capVertices U root).card (capDegrees S U root)
     (capLengths S U root x) xCritical)
  atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 have hU:U.Nonempty:=Finset.card_pos.mp (by omega)
 have hdeg:=candidate_root_degree S hS U hU h hCover root hr
 have hc1:1≤S.degree root:=by omega
 have hp:=candidate_cap_degrees_one S hS U hU h root hr
 have hp1:∀i,1≤capDegrees S U root i:=fun i=>by rw [hp i]
 have hp2:∀i,capDegrees S U root i≤2:=fun i=>by rw [hp i];norm_num
 have hAnalytic:=actual_fixed_genus_root_cap_uniform P G g (∑i∈U,d i) (S.degree root) hg hc1
  (capVertices U root).card (capDegrees S U root) hp1 hp2 L0 hL0
 let Q:ℝ:=(2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
 let D:ℝ:=Q*(rootBoxConstant P G S U h d L0+1)
 have hQ:0<Q:=by dsimp [Q];positivity
 have hD:0<D:=by dsimp [D];exact mul_pos hQ (by linarith [rootBoxConstant_nonneg P G S U h d L0])
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 have ht:=Metric.tendstoUniformlyOn_iff.mp hAnalytic (eps/D) (div_pos heps hD)
 filter_upwards [ht,eventually_ge_atTop (max (∑i∈U,d i) 2)] with n hn hLarge
 intro x hx
 have hn2:2≤n:=(le_max_right _ _).trans hLarge
 have hna:(∑i∈U,d i)≤n:=(le_max_left _ _).trans hLarge
 have hxRoot:∀i,physicalLengths S x root i∈Icc (0:ℝ) L0:=fun _=>hx _
 have hxCaps:∀i j,capLengths S U root x i j∈Icc (0:ℝ) L0:=fun _ _=>hx _
 have hh:=hn (physicalLengths S x root,capLengths S U root x) ⟨hxRoot,hxCaps⟩
 have hb:=actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 x hx
 have hm:|Q*rootVolumeProduct P G S U h d x|≤D:=by
  rw [abs_of_nonneg (mul_nonneg hQ.le hb.1)]
  exact mul_le_mul_of_nonneg_left (hb.2.trans (by linarith)) hQ.le
 rw [Real.dist_eq,
  actual_candidate_fixed_genus_identity P G S hS U hc h d hRoot hCover root hr g n hg hn2 hna x
   (fun e=>(hx e).1)]
 have hDiff:criticalAmplitude P G S U h d root x*
    capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x) xCritical-
   Q*rootVolumeProduct P G S U h d x*
    (PowerSeries.coeff (n-∑i∈U,d i)
     (capProductSeries P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)*
      boundarySeries P G g (S.degree root) (physicalLengths S x root))/
      realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(S.degree root-1))=
   (Q*rootVolumeProduct P G S U h d x)*
    (xCritical^(((∑i∈U,d i):ℤ)-(S.degree root:ℤ))*
      (∏i,boundaryFactor y₀ (physicalLengths S x root i))*
       capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x) xCritical-
     PowerSeries.coeff (n-∑i∈U,d i)
      (capProductSeries P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)*
       boundarySeries P G g (S.degree root) (physicalLengths S x root))/
       realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(S.degree root-1)):=by
  dsimp only [criticalAmplitude,Q]
  ring
 change |criticalAmplitude P G S U h d root x*_
   -Q*rootVolumeProduct P G S U h d x*_|<eps
 rw [hDiff,abs_mul]
 calc
  _≤D*|xCritical^(((∑i∈U,d i):ℤ)-(S.degree root:ℤ))*
      (∏i,boundaryFactor y₀ (physicalLengths S x root i))*
       capProductValue P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x) xCritical-
     PowerSeries.coeff (n-∑i∈U,d i)
      (capProductSeries P G (capVertices U root).card (capDegrees S U root) (capLengths S U root x)*
       boundarySeries P G g (S.degree root) (physicalLengths S x root))/
       realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)/(n:ℝ)^(S.degree root-1)|:=
    mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  _<D*(eps/D):=mul_lt_mul_of_pos_left (by simpa only [Real.dist_eq,Nat.cast_sum] using hh) hD
  _=eps:=mul_div_cancel₀ eps hD.ne'

end WP.V5.FixedLeading
