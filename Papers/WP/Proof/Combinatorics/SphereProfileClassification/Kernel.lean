import Papers.WP.Proof.Combinatorics.SphereProfileClassification.Profiles
import Papers.WP.Proof.Combinatorics.RootedProfile.Classified

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical
universe u v
namespace WP.V5.SphereProfile
open WP WP.External WP.Critical
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedProfile WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph

/-- The COMPLETE original sphere kernel equals its one ACTUAL zero-genus
profile; no profile overcount or selected allocation is substituted. -/
theorem actual_sphere_joint_kernel_profile (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)
 (h d:Fin q→ℕ)(hZero:∀i∈U,h i=0)(hEuler:r+1=q)(n:ℕ)(x:Fin r→ℝ):
 let p:=actualProfileIndex S U (fun _=>0) hU hS
 jointKernel P G S U h d 0 n x=
  profileKernel P G S U h d 0 n (actualProfileAllocations S U p.order 0) x:=by
 let p:=actualProfileIndex S U (fun _=>0) hU hS
 have hAll:=actual_full_genus_profile_mem S hS U hU h (fun _=>0) 0
  (fun i hi=>(hZero i hi).symm) (by simpa only [Finset.sum_const_zero,zero_add] using hEuler)
 rw [Nat.zero_sub] at hAll
 have hFamily:profileGenusFamily r U h 0 (actualProfileAllocations S U p.order 0)={fun _=>0}:=by
  apply Finset.Subset.antisymm
  · intro a ha
    have hh:=(profileGenusFamily_exact S hS U h 0 _ (by simpa only [Nat.zero_sub] using actualProfileAllocations_sum S U p.order 0) a).mp ha
    have hFull:=(completeGenusFamily_exact S hS U h 0 a).mpr ⟨hh.1,hh.2.1⟩
    exact Finset.mem_singleton.mpr (actual_sphere_allocation_zero S hS U h a hFull).1
  · intro a ha
    rw [Finset.mem_singleton] at ha
    subst a
    exact hAll
 dsimp only
 rw [actual_sphere_joint_kernel P G S hS U h d n x,ite_eq_left ⟨hZero,hEuler⟩,
  profileKernel,hFamily,Finset.sum_singleton]

/-- The original sphere kernel has its literal source coefficient and
actual Phi_0' parent, with every cusp label, root WP volume, factorial and
physical slot retained. The profile is the actual graph classification. -/
theorem actual_sphere_joint_parent_ratio (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hU:U.Nonempty)
 (h d:Fin q→ℕ)(hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (n:ℕ)(hn:3≤n)(hN:(∑i∈U,d i)≤n)(x:Fin r→ℝ)(hx:∀e,0≤x e):
 let p:=actualProfileIndex S U (fun _=>0) hU hS
 jointKernel P G S U h d 0 n x/cuspVolume G 0 n=
  ((n:ℝ)*(2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*
   (PowerSeries.coeff (n-∑i∈U,d i)
    (classifiedGraphSeries P G (p.one+p.two) p.stable 0 (capDegreesOf S U p.order)
     (stableDegreesOf S U p.order) (capLengthsOf S U p.order x) (stableLengthsOf S U p.order x))/
    realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)):=by
 let p:=actualProfileIndex S U (fun _=>0) hU hS
 have hFam:=(complete_sphere_genus_family S hS U h)
 have hZeroMem:(fun _=>0)∈completeGenusFamily r U h 0:=by
  rw [hFam,ite_eq_left ⟨hZero,hEuler⟩]
  exact Finset.mem_singleton_self _
 have hDef:genusDeficit r q U h=0:=(actual_sphere_allocation_zero S hS U h _ hZeroMem).2.2.2
 have he:=actual_classified_profile_parent_ratio S U p.order P G hS h d 0 n (by omega)
  (by unfold Stable;omega) hRoot hN x hx
 rw [hDef,Nat.zero_sub,ite_eq_left (Nat.zero_le 0)] at he
 dsimp only
 rw [actual_sphere_joint_kernel_profile P G S hS U hU h d hZero hEuler n x]
 exact he

end WP.V5.SphereProfile
