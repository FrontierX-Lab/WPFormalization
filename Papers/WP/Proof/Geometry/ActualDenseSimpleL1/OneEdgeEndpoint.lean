import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Skeleton
import Papers.WP.Proof.Coefficients.ClassifiedWeight.EndpointSimple
import Papers.WP.Proof.Spectral.Huang.InverseShortCurveMean.Volume
import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Growth

/-! The original one-edge physical allocation bound in (U.3). It uses
the actual labeled cut kernel with zero-boundary majorization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open scoped Classical BigOperators Topology
universe u v w z

namespace WP.V5.DenseSimple
open Set Filter WP.External WP.RandomGeometry WP.Critical WP.Critical.CutGraphOrbits
open WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.ClassifiedWeight
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient
open WP.V5.Stage1.OtherDisjointPairs WP.V5.Spectral.InverseShort

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
variable {Q a b c : ℕ} (S : CutSkeleton 1 Q) (R : CutVertexPartition Q a b c)

private def oneEdgeStableDegrees : Fin c → ℕ := fun i => S.degree (R.stableVertex i)

private def oneEdgePhysicalAllocationVolume (g n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ stableNatAllocations c (g-(2-Q)) (oneEdgeStableDegrees S R),
    ∑ σ : Fin n → Fin Q, if ∀ i, WP.Stable ((S.cutData (R.genusVector k) σ).genus i)
        ((S.cutData (R.genusVector k) σ).boundaryCount i) then
      (S.cutData (R.genusVector k) σ).volumeProduct G (fun _ => x) else 0

private theorem one_edge_allocation_zero_product (h1 : ∀ i, S.degree (R.oneVertex i) = 1)
    (h2 : ∀ i, S.degree (R.twoVertex i) = 2) (k : Fin c → ℕ) :
    (∏ i, boundarySeries P G (R.genusVector k i) (S.degree i) (fun _ => 0)) =
      capProductSeries P G (a+b) (capDegrees a b) (fun _ _ => 0) *
      ∏ i, boundarySeries P G (k i) (oneEdgeStableDegrees S R i) (fun _ => 0) := by
  have h := Equiv.prod_comp R.vertices.symm
    (fun i => boundarySeries P G (R.genusVector k i) (S.degree i) (fun _ => 0))
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type] at h
  rw [←h]
  have hA (i : Fin a) :
      boundarySeries P G (R.genusVector k (R.vertices.symm (Sum.inl i)))
          (S.degree (R.vertices.symm (Sum.inl i))) (fun _ => 0) =
        boundarySeries P G 0 1 (fun _ => 0) := by
    simp only [CutVertexPartition.genusVector,R.vertices.apply_symm_apply]
    exact congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0)) (h1 i)
  have hB (i : Fin b) :
      boundarySeries P G (R.genusVector k (R.vertices.symm (Sum.inr (Sum.inl i))))
          (S.degree (R.vertices.symm (Sum.inr (Sum.inl i)))) (fun _ => 0) =
        boundarySeries P G 0 2 (fun _ => 0) := by
    simp only [CutVertexPartition.genusVector,R.vertices.apply_symm_apply]
    exact congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0)) (h2 i)
  simp_rw [hA,hB]
  unfold capProductSeries
  rw [Fin.prod_univ_add]
  have hA' (i : Fin a) :
      boundarySeries P G 0 (capDegrees a b (Fin.castAdd b i)) (fun _ => 0) =
        boundarySeries P G 0 1 (fun _ => 0) :=
    congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0))
      (Fin.append_left (fun _ : Fin a => (1 : ℕ)) (fun _ : Fin b => 2) i)
  have hB' (i : Fin b) :
      boundarySeries P G 0 (capDegrees a b (Fin.natAdd a i)) (fun _ => 0) =
        boundarySeries P G 0 2 (fun _ => 0) :=
    congrArg (fun p : ℕ => boundarySeries P G 0 p (fun _ => 0))
      (Fin.append_right (fun _ : Fin a => (1 : ℕ)) (fun _ : Fin b => 2) i)
  simp_rw [hA',hB']
  simp only [CutVertexPartition.genusVector,R.vertices.apply_symm_apply,oneEdgeStableDegrees,
    CutVertexPartition.stableVertex]
  ac_rfl

private theorem one_edge_allocation_zero_coefficient (h1 : ∀ i, S.degree (R.oneVertex i) = 1)
    (h2 : ∀ i, S.degree (R.twoVertex i) = 2)
    (g n : ℕ) (hg : 2 ≤ g) (hn : 1 ≤ n) (hQ : Q ≤ 2) :
    oneEdgePhysicalAllocationVolume G S R g n 0 / cuspVolume G g n =
      actualSimpleClassifiedLabeledWeight P G 1 a b c (oneEdgeStableDegrees S R) g n
        (fun _ _ => 0) (fun _ _ => 0) := by
  have hPar : WP.Stable g n := by unfold WP.Stable; omega
  have hSlot : (∑ i,oneEdgeStableDegrees S R i)+a+2*b=2*1 := by
    have h := R.degrees_sum (fun i => S.degree i) h1 h2
    have hq := S.sum_degree
    change (∑ i, S.degree (R.stableVertex i))+a+2*b=2*1
    omega
  have hConn : a+b+c≤1+1 := by rw [←R.components_eq]; exact hQ
  have hDef : fixedGraphGenusDeficit 0 (2*1) 0 (a+b+c) 1 = 2-Q := by
    rw [←R.components_eq]
    unfold fixedGraphGenusDeficit
    omega
  have hDefLe : fixedGraphGenusDeficit 0 (2*1) 0 (a+b+c) 1 ≤ g := by rw [hDef]; omega
  rw [actual_simple_classified_weight_coefficient P G 1 a b c g n (oneEdgeStableDegrees S R)
    hSlot hConn hDefLe hn hPar (fun _ _ => 0) (fun _ _ => 0),hDef]
  unfold oneEdgePhysicalAllocationVolume classifiedGraphSeries stableBoundarySeries allocatedBoundarySeries
  rw [Finset.mul_sum,map_sum,
    Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hSum : (∑ i, R.genusVector k i)+1+1=g+Q := by
    rw [R.genus_sum,((stableNatAllocations_exact _ _ _ _).mp hk).1]
    omega
  have h := WP.V5.Stage1.RootedSkeleton.actual_root_cusp_parent_ratio P G S (R.genusVector k)
    (fun _ => 0) ∅ g n hn hPar (by simp) hSum (by simp) (fun _ => 0) (fun _ => le_rfl)
  have hZero (i : Fin Q) : physicalLengths S (fun _ => (0 : ℝ)) i = fun _ => 0 := rfl
  simpa [hZero,one_edge_allocation_zero_product G S R h1 h2 k] using h

/-- A fixed original one-edge class keeps the exact simple powers in (U.3),
for its complete labeled physical moment. The actual cutoff remains uniform. -/
theorem actual_one_edge_class_cusp_endpoint_bound (hS : S.Connected)
    (h1 : ∀ i, S.degree (R.oneVertex i) = 1)
    (h2 : ∀ i, S.degree (R.twoVertex i) = 2) (hQ : Q≤2)
    (L : ℝ) (_hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop →
      ∀ᶠ j in atTop, ∀ x ∈ Icc (0 : ℝ) L,
        (oneEdgePhysicalAllocationVolume G S R (gs j) (ns j) x/
          cuspVolume G (gs j) (ns j))/(ns j : ℝ) ≤
          C*(gs j : ℝ)^((a : ℝ)-c)*
            (1-primitiveSaddleX (gs j) (ns j)/xCritical)^((3-3*(a : ℝ)-b)/2) := by
  have hp (i : Fin c) : 1 ≤ oneEdgeStableDegrees S R i := S.degree_pos (by norm_num) hS (R.stableVertex i)
  have hSlot : (∑ i,oneEdgeStableDegrees S R i)+a+2*b=2*1 := by
    have h := R.degrees_sum (fun i => S.degree i) h1 h2
    have hq := S.sum_degree
    change (∑ i,S.degree (R.stableVertex i))+a+2*b=2*1
    omega
  have hConn : a+b+c≤1+1 := by rw [←R.components_eq]; exact hQ
  obtain ⟨D,hD,hBd⟩ := actual_simple_classified_weight_cusp_endpoint_bound P G 1 a b c
    (Or.inl rfl) (oneEdgeStableDegrees S R) hp hSlot hConn 0 le_rfl
  refine ⟨Real.exp L*D,mul_pos (Real.exp_pos L) hD,?_⟩
  intro gs ns hg hd
  have hn := cusps_tendsto gs ns hg hd
  filter_upwards [hg.eventually_ge_atTop 2,hn.eventually_ge_atTop 1,hBd gs ns hg hd] with j hgj hnj hj
  intro x hx
  let Q0 := oneEdgePhysicalAllocationVolume G S R (gs j) (ns j) 0/cuspVolume G (gs j) (ns j)
  have hI := hj (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => ⟨le_rfl,le_rfl⟩)
    (fun _ _ => ⟨le_rfl,le_rfl⟩)
  have hEq := one_edge_allocation_zero_coefficient G S R h1 h2 (gs j) (ns j) hgj hnj hQ
  rw [←hEq,pow_one] at hI
  have hnR : 0 ≤ (ns j : ℝ) := Nat.cast_nonneg _
  have hPhi : (oneEdgePhysicalAllocationVolume G S R (gs j) (ns j) x/
      cuspVolume G (gs j) (ns j))/(ns j : ℝ) ≤ Real.exp x*(Q0/(ns j : ℝ)) := by
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hnR
    unfold Q0
    rw [←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
    unfold oneEdgePhysicalAllocationVolume
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro σ _
    split_ifs with hs
    · let cut := S.cutData (R.genusVector k) σ
      have hzero : cut.volumeProduct G (fun _ => 0) =
          ∏ i, cuspVolume G (cut.genus i) (cut.boundaryCount i) := by
        unfold MulticurveCutData.volumeProduct cuspVolume
        apply Finset.prod_congr rfl
        intro i _
        congr 1
        funext j
        unfold MulticurveCutData.boundaryLengths
        split <;> rfl
      have hb (i : Fin Q) : 0 < cut.boundaryCount i := by
        rw [S.boundaryCount_cuspHistogram]
        exact lt_of_lt_of_le (S.degree_pos (by norm_num) hS i) (Nat.le_add_left _ _)
      rw [hzero]
      exact (by simpa only [Fin.sum_univ_one] using
        (actual_cut_volume_interval G cut hs hb (fun _ => x) (fun _ => hx.1)).2)
    · rw [mul_zero]
  have hE : (-(1-1-(a : ℝ)+c)) = (a : ℝ)-c := by ring
  calc
    _ ≤ _ := hPhi
    _ ≤ Real.exp L*(Q0/(ns j : ℝ)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx.2) (div_nonneg hI.1 hnR)
    _ ≤ _ := by
      simpa only [Q0,Nat.cast_one,one_mul,mul_one,hE,mul_assoc] using
        mul_le_mul_of_nonneg_left hI.2 (Real.exp_nonneg L)

private theorem one_edge_allocation_covers_finite_sum {g n : ℕ} (hg : 2 ≤ g) (hQ : Q ≤ 2)
    (s : Finset (BoundedAllocation g n Q))
    (hs : ∀ d ∈ s, d ∈ canonicalAllocations S g n)
    (hFit : ∀ d ∈ s, PartitionAdmissible S R d) (x : ℝ) :
    (∑ d ∈ s, (allocationCutData S d).volumeProduct G (fun _ => x)) ≤
      oneEdgePhysicalAllocationVolume G S R g n x := by
  let V (t : (Fin c → ℕ) × (Fin n → Fin Q)) :=
    if ∀ i, WP.Stable ((S.cutData (R.genusVector t.1) t.2).genus i)
        ((S.cutData (R.genusVector t.1) t.2).boundaryCount i) then
      (S.cutData (R.genusVector t.1) t.2).volumeProduct G (fun _ => x) else 0
  have hA := fun d hd i => (hFit d hd).1 i
  have hB := fun d hd i => (hFit d hd).2.1 i
  have hInj := stableGenera_cusps_injOn R s hA hB
  have hk (d) (hd : d ∈ s) :
      stableGenera R d ∈ stableNatAllocations c (g-(2-Q)) (oneEdgeStableDegrees S R) := by
    apply (stableNatAllocations_exact _ _ _ _).mpr
    have he := ((mem_canonicalAllocations S d).mp (hs d hd)).1
    have hh := R.genus_sum (stableGenera R d)
    rw [stableGenera_recover R d (hA d hd) (hB d hd)] at hh
    change (∑ i, (d.1 i).val)+1+1=g+Q at he
    rw [hh] at he
    exact ⟨by omega,(hFit d hd).2.2⟩
  have hSub : s.image (fun d => (stableGenera R d,d.2)) ⊆
      (stableNatAllocations c (g-(2-Q)) (oneEdgeStableDegrees S R)) ×ˢ Finset.univ := by
    intro v hv
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_product.mpr ⟨hk d hd,Finset.mem_univ _⟩
  calc
    _ = ∑ d ∈ s, V (stableGenera R d,d.2) := by
      apply Finset.sum_congr rfl
      intro d hd
      dsimp only [V]
      have he : S.cutData (R.genusVector (stableGenera R d)) d.2 = allocationCutData S d := by
        rw [stableGenera_recover R d (hA d hd) (hB d hd)]
        rfl
      rw [he]
      exact (ite_eq_left (show ∀ i, WP.Stable ((allocationCutData S d).genus i)
        ((allocationCutData S d).boundaryCount i) from ((mem_canonicalAllocations S d).mp (hs d hd)).2)).symm
    _ = ∑ t ∈ s.image (fun d => (stableGenera R d,d.2)), V t := (Finset.sum_image hInj).symm
    _ ≤ ∑ t ∈ (stableNatAllocations c (g-(2-Q)) (oneEdgeStableDegrees S R)) ×ˢ Finset.univ,V t := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hSub
      intro t _ _
      dsimp only [V]
      split_ifs
      · exact volume_nonnegative P G _ _
      · rfl
    _ = _ := by rw [Finset.sum_product]; rfl

variable {H : HyperbolicCurveGeometry.{u,v,w} G}
  (Top : MulticurveTopology.{u,v,w,z} G H)

/-- The one-edge case of (U.3) for the actual original unoriented cut
orbits of any fixed admissible topology. All actual labeled overcounts
are controlled by injection, including when both endpoints lie on a
single component. -/
theorem actual_one_edge_orbit_class_cusp_endpoint_bound (hS : S.Connected)
    (h1 : ∀ i, S.degree (R.oneVertex i) = 1)
    (h2 : ∀ i, S.degree (R.twoVertex i) = 2)
    (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop →
      ∀ᶠ j in atTop, ∀ x ∈ Icc (0 : ℝ) L,
        ∀ s : Finset (Orbits Top S (g:=gs j) (n:=ns j)),
        (∀ o ∈ s, PartitionAdmissible S R (boundedAllocation Top S o)) →
        ((∑ o ∈ s, (Top.cut o.val).volumeProduct G (fun _ => x))/
          cuspVolume G (gs j) (ns j))/(ns j : ℝ) ≤
          C*(gs j : ℝ)^((a : ℝ)-c)*
            (1-primitiveSaddleX (gs j) (ns j)/xCritical)^((3-3*(a : ℝ)-b)/2) := by
  have hQ : Q ≤ 2 := WP.RandomGeometry.OneEdgeCut.components_le_two S.emptyCuspData hS
  obtain ⟨C,hC,hB⟩ := actual_one_edge_class_cusp_endpoint_bound G S R hS h1 h2 hQ L hL
  refine ⟨C,hC,?_⟩
  intro gs ns hg hd
  filter_upwards [hB gs ns hg hd,hg.eventually_ge_atTop 2] with j hj hgj
  intro x hx s hs
  let A := s.image (boundedAllocation Top S)
  have hSub (d) (hd : d ∈ A) : d ∈ canonicalAllocations S (gs j) (ns j) := by
    obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hd
    exact boundedAllocation_mem Top S o
  have hFit (d) (hd : d ∈ A) : PartitionAdmissible S R d := by
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hd
    exact hs o ho
  have hs' : (∑ o ∈ s, (Top.cut o.val).volumeProduct G (fun _ => x)) ≤
      oneEdgePhysicalAllocationVolume G S R (gs j) (ns j) x := by
    calc
      _ = ∑ o ∈ s, (allocationCutData S (boundedAllocation Top S o)).volumeProduct G
          (fun _ => x) := by
        apply Finset.sum_congr rfl
        intro o _
        exact (realization Top S o).isomorphism.volumeProduct_eq G _ (fun _ => hx.1) (Top.cut_stable o.val)
      _ = ∑ d ∈ A, (allocationCutData S d).volumeProduct G (fun _ => x) :=
        (Finset.sum_image (f:=fun d => (allocationCutData S d).volumeProduct G (fun _ => x))
          (fun o _ p _ h => boundedAllocation_injective Top S h)).symm
      _ ≤ _ := one_edge_allocation_covers_finite_sum G S R hgj hQ A hSub hFit x
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hs' ENNReal.toReal_nonneg)
    (Nat.cast_nonneg _)).trans (hj x hx)

end WP.V5.DenseSimple
