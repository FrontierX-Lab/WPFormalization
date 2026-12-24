import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Profile
import Papers.WP.Proof.Combinatorics.RootedSkeleton.ParentRatio
import Papers.WP.Proof.Combinatorics.SkeletonSeries.NormalizedSum

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators
universe uu vv
namespace WP.V5.Stage1.OtherDisjointPairs
open Set WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph

/-- Exact COMPLETE original cusp-label sum for an UNROOTED two-edge
skeleton. Taking U=empty in the already proved scalar identity introduces
no carrier object or field. Loops, parallel edges and all zero cusp fibres stay. -/
lemma unrooted_cusp_parent_ratio (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {Q : ℕ} (S : CutSkeleton 2 Q) (a : Fin Q→ℕ) (g n : ℕ)
    (hn : 1≤n) (hs : Stable g n) (he : (∑i,a i)+2+1=g+Q)
    (x : Fin 2→ℝ) (hx : ∀e,0≤x e) :
    (∑sigma : Fin n→Fin Q,
      if (∀i,Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) then
        (S.cutData a sigma).volumeProduct G x else 0)/cuspVolume G g n=
      ((n : ℝ)*(2*Real.pi^2)^(-(2 : ℤ)))*
        (PowerSeries.coeff n (∏i,boundarySeries P G (a i) (S.degree i) (physicalLengths S x i))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  simpa using WP.V5.Stage1.RootedSkeleton.actual_root_cusp_parent_ratio P G S a
    (fun _ => 0) ∅ g n hn hs (by simp) he (by simp) x hx

/-- The original n=0 and unstable-prefix conventions are retained BEFORE
parent marking: the unscaled same-G label identity holds for every n. -/
lemma unrooted_cusp_sum_all_n (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {Q : ℕ} (S : CutSkeleton 2 Q) (a : Fin Q→ℕ) (n : ℕ)
    (x : Fin 2→ℝ) (hx : ∀e,0≤x e) :
    (∑sigma : Fin n→Fin Q,
      if (∀i,Stable ((S.cutData a sigma).genus i) ((S.cutData a sigma).boundaryCount i)) then
        (S.cutData a sigma).volumeProduct G x else 0)=
      (n.factorial : ℝ)*(2*Real.pi^2)^((3*(∑i,(a i : ℤ))+4+(n : ℤ)-3*(Q : ℤ)))*
        PowerSeries.coeff n (∏i,boundarySeries P G (a i) (S.degree i) (physicalLengths S x i)) := by
  simpa only [Nat.cast_ofNat,show (2 : ℤ)*2=4 by norm_num] using actual_wp_cusp_label_sum_normalized P G S a n x hx

lemma skeleton_product_coefficient_nonnegative (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {Q : ℕ} (S : CutSkeleton 2 Q) (hS : S.Connected) (a : Fin Q→ℕ)
    (x : Fin 2→ℝ) (hx : ∀e,0≤x e) (n : ℕ) :
    0≤PowerSeries.coeff n (∏i,boundarySeries P G (a i) (S.degree i) (physicalLengths S x i)) := by
  apply coeff_prod_nonnegative
  intro i _ j
  simpa only [boundarySeries,PowerSeries.coeff_mk] using
    (boundary_coefficient_sandwich P G (a i) (S.degree i) (S.degree_pos (by norm_num) hS i)
      (physicalLengths S x i) (fun t => hx _) j).1

lemma physicalLengths_zero {Q : ℕ} (S : CutSkeleton 2 Q) (i : Fin Q) :
    physicalLengths S (0 : Fin 2→ℝ) i=(fun _ => 0) := by
  funext t
  rfl

lemma physical_slot_sum {Q : ℕ} (S : CutSkeleton 2 Q) (x : Fin 2→ℝ) :
    (∑i,∑t,physicalLengths S x i t)=2*(x 0+x 1) := by
  have he (i : Fin Q) : (∑t,physicalLengths S x i t)=
      ∑q : {e : Fin 2×Fin 2 // S.edgeVertex e=i},x q.val.1 :=
    Equiv.sum_comp (sideLab S i) (fun q => x q.val.1)
  simp_rw [he]
  rw [←Fintype.sum_sigma' (fun (i : Fin Q) (q : {e : Fin 2×Fin 2 // S.edgeVertex e=i}) => x q.val.1)]
  have hh := Equiv.sum_comp (Equiv.sigmaFiberEquiv S.edgeVertex) (fun e => x e.1)
  change (∑q : Σi : Fin Q,{e : Fin 2×Fin 2 // S.edgeVertex e=i},x q.2.val.1)=
    ∑e : Fin 2×Fin 2,x e.1 at hh
  rw [hh]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

lemma physical_boundary_budget {Q : ℕ} (S : CutSkeleton 2 Q) (x : Fin 2→ℝ) :
    graphBoundaryBudget (fun i => S.degree i) (physicalLengths S x)=Real.exp (x 0+x 1) := by
  unfold graphBoundaryBudget boundaryBudget
  rw [←Real.exp_sum,←Finset.sum_div,physical_slot_sum]
  congr 1
  ring

/-- A genuine uniform physical majorant: every actual prescribed boundary
is retained on the left; the already proved coefficient sandwich compares
it with the SAME-G zero-boundary product, with the exact boundary budget. -/
lemma physical_coefficient_majorant_zero (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {Q : ℕ} (S : CutSkeleton 2 Q) (hS : S.Connected) (a : Fin Q→ℕ)
    (x : Fin 2→ℝ) (hx : ∀e,0≤x e) (n : ℕ) :
    PowerSeries.coeff n (∏i,boundarySeries P G (a i) (S.degree i) (physicalLengths S x i))≤
      Real.exp (x 0+x 1)*PowerSeries.coeff n
        (∏i,boundarySeries P G (a i) (S.degree i) (fun _ => 0)) := by
  have hp := S.degree_pos (by norm_num) hS
  have h := boundary_product_sandwich P G (fun i => S.degree i) a (physicalLengths S x) hp
    (fun i t => hx _) n
  have hz := boundary_product_sandwich P G (fun i => S.degree i) a (fun _ _ => 0) hp
    (fun _ _ => le_rfl) n
  rw [physical_boundary_budget] at h
  exact h.2.2.trans (mul_le_mul_of_nonneg_left hz.2.1 (Real.exp_pos _).le)

end WP.V5.Stage1.OtherDisjointPairs
