import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.CuspIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators
universe uu vv
namespace WP.V5.Stage1.OtherDisjointPairs
open Set WP.External WP.Critical WP.Task2.CoefficientsWindows
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedCoefficient

variable {Q u v w : ℕ} (S : CutSkeleton 2 Q) (R : CutVertexPartition Q u v w)

def stableDegrees : Fin w→ℕ := fun i => S.degree (R.stableVertex i)

def partitionSeries (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (N : ℕ) (x : Fin 2→ℝ) : PowerSeries ℝ :=
  ∑b∈stableNatAllocations w N (stableDegrees S R),
    ∏c,boundarySeries P G (R.genusVector b c) (S.degree c) (physicalLengths S x c)

/-- Complete same-G physical volume sum: every stable-base genus vector,
ALL original cusp labels and the literal unstable-zero convention remain. -/
def partitionVolume (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (g n : ℕ) (x : Fin 2→ℝ) : ℝ :=
  ∑b∈stableNatAllocations w (g-(3-Q)) (stableDegrees S R),∑sigma : Fin n→Fin Q,
    if (∀i,Stable ((S.cutData (R.genusVector b) sigma).genus i)
      ((S.cutData (R.genusVector b) sigma).boundaryCount i)) then
        (S.cutData (R.genusVector b) sigma).volumeProduct G x else 0

lemma zero_product_partition (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (h1 : ∀i,S.degree (R.oneVertex i)=1) (h2 : ∀i,S.degree (R.twoVertex i)=2)
    (b : Fin w→ℕ) :
    (∏c,boundarySeries P G (R.genusVector b c) (S.degree c) (fun _ => 0))=
      capProductSeries P G (u+v) (capDegrees u v) (fun _ _ => 0)*
        ∏i,boundarySeries P G (b i) (stableDegrees S R i) (fun _ => 0) := by
  have h := Equiv.prod_comp R.vertices.symm
    (fun c => boundarySeries P G (R.genusVector b c) (S.degree c) (fun _ => 0))
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at h
  rw [←h]
  have ho (i : Fin u) :
      boundarySeries P G (R.genusVector b (R.vertices.symm (Sum.inl i)))
        (S.degree (R.vertices.symm (Sum.inl i))) (fun _ => 0)=boundarySeries P G 0 1 (fun _ => 0) := by
    simp only [CutVertexPartition.genusVector,R.vertices.apply_symm_apply]
    exact congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0)) (h1 i)
  have ht (i : Fin v) :
      boundarySeries P G (R.genusVector b (R.vertices.symm (Sum.inr (Sum.inl i))))
        (S.degree (R.vertices.symm (Sum.inr (Sum.inl i)))) (fun _ => 0)=boundarySeries P G 0 2 (fun _ => 0) := by
    simp only [CutVertexPartition.genusVector,R.vertices.apply_symm_apply]
    exact congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0)) (h2 i)
  simp_rw [ho,ht]
  have hc : capProductSeries P G (u+v) (capDegrees u v) (fun _ _ => 0)=
      (∏_i : Fin u,boundarySeries P G 0 1 (fun _ => 0))*
        ∏_i : Fin v,boundarySeries P G 0 2 (fun _ => 0) := by
    unfold capProductSeries
    rw [Fin.prod_univ_add]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0)) (by simp [capDegrees])
    · apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0)) (by simp [capDegrees])
  rw [hc]
  simp only [CutVertexPartition.genusVector,R.vertices.apply_symm_apply,
    stableDegrees,CutVertexPartition.stableVertex]
  ac_rfl

lemma partition_zero_series (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (h1 : ∀i,S.degree (R.oneVertex i)=1) (h2 : ∀i,S.degree (R.twoVertex i)=2) (N : ℕ) :
    partitionSeries S R P G N 0=
      classifiedGraphSeries P G (u+v) w N (capDegrees u v) (stableDegrees S R)
        (fun _ _ => 0) (fun _ _ => 0) := by
  unfold partitionSeries classifiedGraphSeries stableBoundarySeries allocatedBoundarySeries
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simpa only [physicalLengths_zero] using zero_product_partition S R P G h1 h2 b

lemma allocated_genus_euler {g N : ℕ} (hg : 3≤g) (hQ : Q≤3) (hN : N=g-(3-Q))
    (b : Fin w→ℕ) (hb : b∈stableNatAllocations w N (stableDegrees S R)) :
    (∑c,R.genusVector b c)+2+1=g+Q := by
  have hs := ((stableNatAllocations_exact w N (stableDegrees S R) b).mp hb).1
  rw [R.genus_sum,hs]
  omega

lemma partition_volume_ratio (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (g n : ℕ) (hg : 3≤g) (hQ : Q≤3) (hn : 1≤n)
    (x : Fin 2→ℝ) (hx : ∀e,0≤x e) :
    partitionVolume S R P G g n x/cuspVolume G g n=
      ((n : ℝ)*(2*Real.pi^2)^(-(2 : ℤ)))*
        (PowerSeries.coeff n (partitionSeries S R P G (g-(3-Q)) x)/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  unfold partitionVolume partitionSeries
  rw [map_sum,Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  exact unrooted_cusp_parent_ratio P G S (R.genusVector b) g n hn (by unfold Stable;omega)
    (allocated_genus_euler S R hg hQ rfl b hb) x hx

lemma partition_coefficient_majorant (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (hS : S.Connected) (N n : ℕ) (x : Fin 2→ℝ) (hx : ∀e,0≤x e) :
    PowerSeries.coeff n (partitionSeries S R P G N x)≤
      Real.exp (x 0+x 1)*PowerSeries.coeff n (partitionSeries S R P G N 0) := by
  unfold partitionSeries
  rw [map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  simpa only [physicalLengths_zero] using
    physical_coefficient_majorant_zero P G S hS (R.genusVector b) x hx n

/-- The actual full physical genus/cusp sum has the source n/P²
coefficient normalization and a TRUE bounded-boundary majorant. This is
not a supplied graph-volume or second-moment estimate. -/
lemma partition_volume_majorant (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    (hS : S.Connected) (h1 : ∀i,S.degree (R.oneVertex i)=1)
    (h2 : ∀i,S.degree (R.twoVertex i)=2)
    (g n : ℕ) (hg : 3≤g) (hQ : Q≤3) (hn : 1≤n)
    (x : Fin 2→ℝ) (hx : ∀e,0≤x e) :
    partitionVolume S R P G g n x/cuspVolume G g n≤
      ((n : ℝ)*(2*Real.pi^2)^(-(2 : ℤ)))*Real.exp (x 0+x 1)*
        (PowerSeries.coeff n (classifiedGraphSeries P G (u+v) w (g-(3-Q))
          (capDegrees u v) (stableDegrees S R) (fun _ _ => 0) (fun _ _ => 0))/
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) := by
  have hs : Stable g n := by unfold Stable;omega
  have hp : 0<realCoeff (iteratedDeriv 1 (Phi P g)) (n-1) := by
    rw [parent_coefficient_geometric P G g n hn hs]
    exact div_pos (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn) (by positivity)
  rw [partition_volume_ratio S R P G g n hg hQ hn x hx]
  have hi := div_le_div_of_nonneg_right (partition_coefficient_majorant S R P G hS (g-(3-Q)) n x hx) hp.le
  have ht := mul_le_mul_of_nonneg_left hi
    (show 0≤((n : ℝ)*(2*Real.pi^2)^(-(2 : ℤ))) by positivity)
  rw [partition_zero_series S R P G h1 h2] at ht
  convert ht using 1;ring

end WP.V5.Stage1.OtherDisjointPairs
