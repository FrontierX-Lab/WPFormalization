import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Fold
import Papers.WP.Proof.Local.TwoRootKernelFold.FiniteFold

/-! The true original root cap places BOTH inherited genus/cusp types in
one fixed finite box, independently of ambient genus/cusp count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.Spectral
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.GenuineChildCut
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.PairSigned WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.RootedNonleading
/-- The actual nonleading allocations reduce to the fixed finite box of
two root types, with the original nonleading WP density for each type. -/
theorem all_nonleading_allocations_finite_joint_kernels (g M : ℕ) {n k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q)=
      ∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)),
        let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (nonleadingKernel (G := G) (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d x.val (g := g) (n := n))
        else 0:=by
  let T:=twoRootSkeleton p (Equiv.refl (Fin (Fintype.card (SlotPattern.Edge p))))
  let U : Finset (Fin (Fintype.card (Vertex p)+1)):=({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))
  calc
    _=∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)),
        if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
            (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
          nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0:=by
      apply tsum_congr
      intro a
      have hMask : (if cutAllocationLeading ((twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2)
          {selectedRoots p 0, selectedRoots p 1} then 0 else 1) *
          admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q =
        nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q := by
        unfold nonleadingAllocationKernel
        split_ifs <;> simp
      have hOld := finite_actual_root_type_partition F g M p a (Equiv.refl _) x
        R S hR hS j k hj hk f q
      nth_rw 1 [← hMask, ← hOld]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : (∀ i, a.1 (selectedRoots p i) = (t.1 i).val) ∧
        (∀ i, cuspCount ((twoRootSkeleton p (Equiv.refl _)).cutData a.1 a.2) (selectedRoots p i) = (t.2 i).val)
      · simpa only [T, ite_eq_left ht] using hMask
      · simp only [T, ite_eq_right ht, mul_zero]
    _=∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)),∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
            (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
          nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0:=by
      exact Summable.tsum_finsetSum (L:=.unconditional _) (fun _ _=>ENNReal.summable)
    _=_:=by
      apply Finset.sum_congr rfl
      intro t _ht
      let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
      let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
      have hiff (a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1))) :
          ((∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
            (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val)) ↔
          (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i):=by
        simp_rw [cuspCount_histogram]
        exact (selected_pair_data_iff p a.1 (fun i=>(t.1 i).val)).and
          (selected_pair_data_iff p (fun v=>cutCuspHistogram a.2 v) (fun i=>(t.2 i).val))
      have heq :
          (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
                (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
              nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
          ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
              nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0:=by
        apply tsum_congr
        intro a
        simp only [hiff a]
      rw [heq]
      change (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
              nonleadingAllocationKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
          let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1
            L0.val L0.property R hR j hj (positiveTest f) /
            wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
              (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
          ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1
            L1.val L1.property S hS k hk (positiveTest q) /
            wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
              (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
          ENNReal.ofReal (nonleadingKernel (G := G) (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d x.val (g := g) (n := n))
        else 0
      by_cases hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2
      · rw [dite_eq_left hs]
        exact nonleading_joint_kernel_at_fixed_types F p hConn h d g M hs.1 hs.2.1
          hs.2.2.1 hs.2.2.2 x R S hR hS j k hj hk f q
      · rw [dite_eq_right hs]
        apply ENNReal.tsum_eq_zero.mpr
        intro a
        by_cases ha : (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i)
        · rw [ite_eq_left ha]
          by_contra hnz
          apply hs
          have haN : admissiblePositiveKernel F g M p a (Equiv.refl _) x
              R S hR hS j k hj hk f q ≠ 0 := by
            intro hZero
            exact hnz (by simp [nonleadingAllocationKernel, hZero])
          have hp:=nonzero_admissible_root_specs F g M p a (Equiv.refl _) x
            R S hR hS j k hj hk f q haN
          let E:=T.cutData a.1 a.2
          have hg0:=ha.1 (selectedRoots p 0) (by simp [U])
          have hg1:=ha.1 (selectedRoots p 1) (by simp [U])
          have hd0 : cuspCount E (selectedRoots p 0)=d (selectedRoots p 0):=
            (cuspCount_histogram T a.1 a.2 _).trans (ha.2 _ (by simp [U]))
          have hd1 : cuspCount E (selectedRoots p 1)=d (selectedRoots p 1):=
            (cuspCount_histogram T a.1 a.2 _).trans (ha.2 _ (by simp [U]))
          change (2*a.1 (selectedRoots p 0)+cuspCount E (selectedRoots p 0)+k1≤M+2 ∧
              WP.Stable (a.1 (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)+k1)) ∧
            (2*a.1 (selectedRoots p 1)+cuspCount E (selectedRoots p 1)+k2≤M+2 ∧
              WP.Stable (a.1 (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)+k2)) at hp
          rw [hg0,hg1,hd0,hd1] at hp
          exact ⟨hp.1.2,hp.2.2,hp.1.1,hp.2.1⟩
        · exact ite_eq_right ha

end WP.V5.Stage1.PairKernelFold
