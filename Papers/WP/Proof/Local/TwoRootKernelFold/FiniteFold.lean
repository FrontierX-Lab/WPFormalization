import Papers.WP.Proof.Local.TwoRootKernelFold.FiniteTypes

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

open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries
/-- The ordered root selector is exactly a two-entry finite function;
no root interchange or hidden factorial is present. -/
theorem selected_pair_data_iff {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (b : Fin (Fintype.card (Vertex p)+1)→ℕ) (t : Fin 2→ℕ) :
    (∀i,b (selectedRoots p i)=t i) ↔
      ∀v∈({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))),b v=(if v=selectedRoots p 0 then t 0 else t 1):=by
  have h10 : selectedRoots p 1≠selectedRoots p 0:=by
    intro hh
    exact (by decide : (1 : Fin 2)≠0) ((selectedRoots_injective p) hh)
  constructor
  · intro hb v hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · simp only [ite_true]
      exact hb 0
    · simp only [ite_eq_right h10]
      exact hb 1
  · intro hb i
    fin_cases i
    · change b (selectedRoots p 0)=t 0
      simpa only [ite_true] using hb (selectedRoots p 0) (by simp)
    · change b (selectedRoots p 1)=t 1
      simpa only [ite_eq_right h10] using hb (selectedRoots p 1) (by simp)

/-- ALL original actual pair allocations are a fixed finite sum of the
existing SAME jointKernel times the TWO actual root I/V functionals.
Only the original normal stable/cap tests zero impossible types. -/
theorem all_admissible_allocations_finite_joint_kernels (g M : ℕ) {n k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q)=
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
          ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
        else 0:=by
  let T:=twoRootSkeleton p (Equiv.refl (Fin (Fintype.card (SlotPattern.Edge p))))
  let U : Finset (Fin (Fintype.card (Vertex p)+1)):=({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))
  calc
    _=∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)),
        if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
            (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
          admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0:=by
      apply tsum_congr
      intro a
      exact (finite_actual_root_type_partition F g M p a (Equiv.refl _) x
        R S hR hS j k hj hk f q).symm
    _=∑t : (Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)),∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
            (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
          admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0:=by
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
              admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
          ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
              admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0:=by
        apply tsum_congr
        intro a
        simp only [hiff a]
      rw [heq]
      change (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
              admissiblePositiveKernel F g M p a (Equiv.refl _) x R S hR hS j k hj hk f q else 0)=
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
          ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
        else 0
      by_cases hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2
      · rw [dite_eq_left hs]
        exact admissible_joint_kernel_at_fixed_types F p hConn h d g M hs.1 hs.2.1
          hs.2.2.1 hs.2.2.2 x R S hR hS j k hj hk f q
      · rw [dite_eq_right hs]
        apply ENNReal.tsum_eq_zero.mpr
        intro a
        by_cases ha : (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i)
        · rw [ite_eq_left ha]
          by_contra hnz
          apply hs
          have hp:=nonzero_admissible_root_specs F g M p a (Equiv.refl _) x
            R S hR hS j k hj hk f q hnz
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
