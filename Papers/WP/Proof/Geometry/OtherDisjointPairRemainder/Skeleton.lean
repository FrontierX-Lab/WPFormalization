import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Rate
import Papers.WP.Proof.Critical.CutActualEstimate
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators
universe uu vv ww zz
namespace WP.V5.Stage1.OtherDisjointPairs
open Set WP.External WP.Critical WP.Critical.CutGraphOrbits
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ClassifiedCoefficient

lemma volume_nonnegative (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {n r : ℕ} (D : MulticurveCutData n r) (x : Fin r→ℝ) :
    0≤D.volumeProduct G x :=
  Finset.prod_nonneg (fun _ _ => ENNReal.toReal_nonneg)

/-- Reindex the complete selected canonical assignments by the ACTUAL
stable genus vector and every original cusp label. Only nonnegative
physical volume terms are added, including zero/overflow conventions. -/
theorem allocation_volume_sum_le (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {g n Q u v w : ℕ} (S : CutSkeleton 2 Q) (R : CutVertexPartition Q u v w)
    (hg : 3≤g) (hQ : Q≤3) (s : Finset (BoundedAllocation g n Q))
    (hs : ∀a∈s,a∈canonicalAllocations S g n)
    (hfit : ∀a∈s,PartitionAdmissible S R a) (x : Fin 2→ℝ) :
    (∑a∈s,(allocationCutData S a).volumeProduct G x)≤partitionVolume S R P G g n x := by
  let weight : (Fin w→ℕ)×(Fin n→Fin Q)→ℝ := fun b =>
    if (∀c,Stable ((S.cutData (R.genusVector b.1) b.2).genus c)
      ((S.cutData (R.genusVector b.1) b.2).boundaryCount c)) then
        (S.cutData (R.genusVector b.1) b.2).volumeProduct G x else 0
  have h01 := fun a ha i => (hfit a ha).1 i
  have h02 := fun a ha i => (hfit a ha).2.1 i
  have hinj := stableGenera_cusps_injOn R s h01 h02
  have hrecover (a) (ha : a∈s) :
      S.cutData (R.genusVector (stableGenera R a)) a.2=allocationCutData S a := by
    rw [stableGenera_recover R a (h01 a ha) (h02 a ha)]
    rfl
  have hb (a) (ha : a∈s) :
      stableGenera R a∈stableNatAllocations w (g-(3-Q)) (stableDegrees S R) := by
    apply (stableNatAllocations_exact _ _ _ _).mpr
    have he := ((mem_canonicalAllocations S a).mp (hs a ha)).1
    have hh := R.genus_sum (stableGenera R a)
    rw [stableGenera_recover R a (h01 a ha) (h02 a ha)] at hh
    change (∑c,(a.1 c).val)+2+1=g+Q at he
    rw [hh] at he
    exact ⟨by omega,(hfit a ha).2.2⟩
  have hsub : s.image (fun a => (stableGenera R a,a.2)) ⊆
      (stableNatAllocations w (g-(3-Q)) (stableDegrees S R))×ˢFinset.univ := by
    intro b hb'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb'
    exact Finset.mem_product.mpr ⟨hb a ha,Finset.mem_univ _⟩
  have hw (b) : 0≤weight b := by
    dsimp only [weight]
    split_ifs
    · exact volume_nonnegative P G _ x
    · exact le_rfl
  calc
    _ = ∑a∈s,weight (stableGenera R a,a.2) := by
      apply Finset.sum_congr rfl
      intro a ha
      dsimp only [weight]
      rw [hrecover a ha]
      exact (ite_eq_left (show ∀c,Stable ((allocationCutData S a).genus c)
        ((allocationCutData S a).boundaryCount c) from
          ((mem_canonicalAllocations S a).mp (hs a ha)).2)).symm
    _ = ∑b∈s.image (fun a => (stableGenera R a,a.2)),weight b := (Finset.sum_image hinj).symm
    _ ≤ ∑b∈(stableNatAllocations w (g-(3-Q)) (stableDegrees S R))×ˢFinset.univ,weight b :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => hw b)
    _ = partitionVolume S R P G g n x := by rw [Finset.sum_product];rfl

/-- A fixed actual ordered-edge skeleton and specified vertex partition
are bounded by the complete physical genus/cusp allocation sum. Orbit
injectivity is the original cut-classification theorem, so loop flips and
parallel-edge stabilizers are never cancelled or divided out here. -/
theorem orbit_volume_sum_le (P : PsiTheory) (G : WeilPeterssonGeometry.{uu,vv} P)
    {H : HyperbolicCurveGeometry.{uu,vv,ww} G} (T : MulticurveTopology.{uu,vv,ww,zz} G H)
    {g n Q u v w : ℕ} (S : CutSkeleton 2 Q) (R : CutVertexPartition Q u v w)
    (hg : 3≤g) (hQ : Q≤3) (s : Finset (Orbits T S (g:=g) (n:=n)))
    (hfit : ∀o∈s,PartitionAdmissible S R (boundedAllocation T S o))
    (x : Fin 2→ℝ) (hx : ∀e,0≤x e) :
    (∑o∈s,(T.cut o.val).volumeProduct G x)≤partitionVolume S R P G g n x := by
  let a := s.image (boundedAllocation T S)
  have hsub (b) (hb : b∈a) : b∈canonicalAllocations S g n := by
    obtain ⟨o,_,rfl⟩ := Finset.mem_image.mp hb
    exact boundedAllocation_mem T S o
  have hA (b) (hb : b∈a) : PartitionAdmissible S R b := by
    obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hb
    exact hfit o ho
  calc
    _ = ∑o∈s,(allocationCutData S (boundedAllocation T S o)).volumeProduct G x := by
      apply Finset.sum_congr rfl
      intro o _
      exact (realization T S o).isomorphism.volumeProduct_eq G x hx (T.cut_stable o.val)
    _ = ∑b∈a,(allocationCutData S b).volumeProduct G x :=
      (Finset.sum_image (f := fun b : BoundedAllocation g n Q => (allocationCutData S b).volumeProduct G x)
        (fun o _ p _ he => boundedAllocation_injective T S he)).symm
    _ ≤ _ := allocation_volume_sum_le P G S R hg hQ a hsub hA x

end WP.V5.Stage1.OtherDisjointPairs
