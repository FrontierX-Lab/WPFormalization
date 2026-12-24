import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.Product

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.SpherePhysical
open Set Filter WP WP.External WP.RandomGeometry WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedGenus WP.V5.Stage1.ProfilePower WP.V5.Stage1.BoundaryGraph
open WP.V5.SphereProfile

/-- Multiplication by the SAME original root WP-volume product preserves
uniform convergence on its proved physical box. No bound is assumed. -/
theorem uniform_mul_actual_root_volume (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(U:Finset (Fin q))(h d:Fin q→ℕ)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))(L0:ℝ)(hL0:0≤L0)
 (f:ℕ→(Fin r→ℝ)→ℝ)(ell:(Fin r→ℝ)→ℝ)
 (hf:TendstoUniformlyOn f ell atTop {x|∀e,x e∈Icc (0:ℝ) L0}):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  ((2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*f n x)
  (fun x=>((2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*ell x)
  atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 let Q:ℝ:=(2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ))
 let D:ℝ:=Q*(rootBoxConstant P G S U h d L0+1)
 have hQ:0<Q:=by dsimp [Q];positivity
 have hD:0<D:=by dsimp [D];exact mul_pos hQ (by linarith [rootBoxConstant_nonneg P G S U h d L0])
 apply Metric.tendstoUniformlyOn_iff.mpr
 intro eps heps
 filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf (eps/D) (div_pos heps hD)] with n hn
 intro x hx
 have hh:=hn x hx
 have hb:=actual_rootVolumeProduct_box P G S U h d hRoot L0 hL0 x hx
 have hFactor:|Q*rootVolumeProduct P G S U h d x|≤D:=by
  rw [abs_of_nonneg (mul_nonneg hQ.le hb.1)]
  exact mul_le_mul_of_nonneg_left (hb.2.trans (by linarith)) hQ.le
 change dist (Q*rootVolumeProduct P G S U h d x*ell x)
  (Q*rootVolumeProduct P G S U h d x*f n x)<eps
 rw [Real.dist_eq,←mul_sub,abs_mul]
 calc
  _≤D*|ell x-f n x|:=mul_le_mul_of_nonneg_right hFactor (abs_nonneg _)
  _<D*(eps/D):=mul_lt_mul_of_pos_left (by simpa only [Real.dist_eq] using hh) hD
  _=eps:=mul_div_cancel₀ eps hD.ne'

/-- Exact COMPLETE original sphere kernel, normalized by n^c, has the
literal outside product and SAME Phi_0' parent with n^(c-1). -/
theorem actual_sphere_physical_identity (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hc:1≤U.card)
 (h d:Fin q→ℕ)(hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (n:ℕ)(hn:3≤n)(hN:(∑i∈U,d i)≤n)(x:Fin r→ℝ)(hx:∀e,0≤x e):
 (jointKernel P G S U h d 0 n x/cuspVolume G 0 n)/(n:ℝ)^U.card=
 ((2*Real.pi^2)^(-(r:ℤ))/(∏i∈U,((d i).factorial:ℝ)))*rootVolumeProduct P G S U h d x*
  (PowerSeries.coeff (n-∑i∈U,d i)
    (∏v∈Finset.univ\U,boundarySeries P G 0 (S.degree v) (physicalLengths S x v))/
    realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)/(n:ℝ)^(U.card-1)):=by
 have hrt:∀i∈U,Stable (0:ℕ) (S.degree i+d i):=by
  intro i hi
  simpa only [hZero i hi] using hRoot i hi
 have he:=WP.V5.Stage1.RootedSkeleton.actual_root_cusp_parent_ratio P G S (fun _=>0) d U 0 n
  (by omega) (by unfold Stable;omega) hrt
  (by simpa only [Finset.sum_const_zero,zero_add] using hEuler) hN x hx
 have hv:(∏i∈U,wpVolume G 0 (S.degree i+d i)
   (extendBoundaryLengths (S.degree i+d i) (physicalLengths S x i))/
   (2*Real.pi^2)^(dimension 0 (S.degree i+d i)))=rootVolumeProduct P G S U h d x:=by
  apply Finset.prod_congr rfl
  intro i hi
  rw [hZero i hi]
 change rootCuspKernel P G S U d (fun _=>0) n x/cuspVolume G 0 n=_ at he
 rw [hv] at he
 rw [actual_sphere_joint_kernel P G S hS U h d n x,ite_eq_left ⟨hZero,hEuler⟩,he]
 have hp:(n:ℝ)^U.card=(n:ℝ)*(n:ℝ)^(U.card-1):=by
  rw [←pow_succ',Nat.sub_add_cancel hc]
 have hnne:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
 rw [hp]
 field_simp [hnne]

end WP.V5.SpherePhysical
