import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Joint
import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Types

/-! ALL original labelled cusp and exterior genus allocations are the
existing full jointKernel. Only the actual fixed AH root averages factor
out. This supplies the literal numerical dictionary needed by S2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHJointAllocation
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.AHJointKernel
variable {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
  {hc:CompleteAmbient A} {SB:SourceBundle A hc} (W0:ClassicalWPSource SB)
  (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
  (N:NativeBorderedFamilySource Slices M)

include W0 Slices N in
/-- ALL original actual pair allocations are a fixed finite sum of the
existing SAME jointKernel times the TWO actual root I/V functionals.
Only the original normal stable/cap tests zero impossible types. -/
theorem all_actual_orbital_allocations_finite_joint_kernels (g m : ℕ) {n k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (x : PositiveLengths (Fintype.card (SlotPattern.Edge p)))
    (R S B C:ℝ) (f q:ℝ→ℝ) (hf:HuangTest f R B) (hq:HuangTest q S C)
    (hfn:∀t,0≤f t) (hqn:∀t,0≤q t) :
    (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
      admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S)=
      ∑t : (Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
        let h:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.1 0).val else (t.1 1).val
        let d:=fun v : Fin (Fintype.card (Vertex p)+1)=>if v=selectedRoots p 0 then (t.2 0).val else (t.2 1).val
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤ m+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤ m+2 then
          let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1 L0.val f R)*
          ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1 L1.val q S)*
          ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
        else 0:=by
  let T:=twoRootSkeleton p (Equiv.refl (Fin (Fintype.card (SlotPattern.Edge p))))
  let U : Finset (Fin (Fintype.card (Vertex p)+1)):=({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1)))
  calc
    _=∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),∑t : (Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),
        if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
            (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
          admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S else 0:=by
      apply tsum_congr
      intro a
      exact (finite_actual_orbital_type_partition M g m p a (Equiv.refl _) x
        f q R S).symm
    _=∑t : (Fin 2→Fin (m+3))×(Fin 2→Fin (m+3)),∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
        if (∀i,a.1 (selectedRoots p i)=(t.1 i).val) ∧
            (∀i,cuspCount (T.cutData a.1 a.2) (selectedRoots p i)=(t.2 i).val) then
          admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S else 0:=by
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
              admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S else 0)=
          ∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
              admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S else 0:=by
        apply tsum_congr
        intro a
        simp only [hiff a]
      rw [heq]
      change (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
            if (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i) then
              admissibleOrbitalKernel M g m p a (Equiv.refl _) x f q R S else 0)=
        if hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤ m+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤ m+2 then
          let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
          ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 hs.1 L0.val f R)*
          ENNReal.ofReal (huangCarrierFibre G M (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 hs.2.1 L1.val q S)*
          ENNReal.ofReal (jointKernel P G (twoRootSkeleton p (Equiv.refl _))
            ({selectedRoots p 0,selectedRoots p 1} : Finset (Fin (Fintype.card (Vertex p)+1))) h d g n x.val)
        else 0
      by_cases hs : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
          WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
          2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤ m+2 ∧
          2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤ m+2
      · rw [dite_eq_left hs]
        exact fixed_types_actual_joint_kernel W0 Slices M N p hConn h d g m hs.1 hs.2.1
          hs.2.2.1 hs.2.2.2 x f q R S B C hf hq hfn hqn
      · rw [dite_eq_right hs]
        apply ENNReal.tsum_eq_zero.mpr
        intro a
        by_cases ha : (∀i∈U,a.1 i=h i) ∧ (∀i∈U,cutCuspHistogram a.2 i=d i)
        · rw [ite_eq_left ha]
          by_contra hnz
          apply hs
          have hp:=nonzero_orbital_root_specs M g m p a (Equiv.refl _) x
            f q R S hnz
          let E:=T.cutData a.1 a.2
          have hg0:=ha.1 (selectedRoots p 0) (by simp [U])
          have hg1:=ha.1 (selectedRoots p 1) (by simp [U])
          have hd0 : cuspCount E (selectedRoots p 0)=d (selectedRoots p 0):=
            (cuspCount_histogram T a.1 a.2 _).trans (ha.2 _ (by simp [U]))
          have hd1 : cuspCount E (selectedRoots p 1)=d (selectedRoots p 1):=
            (cuspCount_histogram T a.1 a.2 _).trans (ha.2 _ (by simp [U]))
          change (2*a.1 (selectedRoots p 0)+cuspCount E (selectedRoots p 0)+k1≤ m+2 ∧
              WP.Stable (a.1 (selectedRoots p 0)) (cuspCount E (selectedRoots p 0)+k1)) ∧
            (2*a.1 (selectedRoots p 1)+cuspCount E (selectedRoots p 1)+k2≤ m+2 ∧
              WP.Stable (a.1 (selectedRoots p 1)) (cuspCount E (selectedRoots p 1)+k2)) at hp
          rw [hg0,hg1,hd0,hd1] at hp
          exact ⟨hp.1.2,hp.2.2,hp.1.1,hp.2.1⟩
        · exact ite_eq_right ha


end WP.V5.AHJointAllocation
