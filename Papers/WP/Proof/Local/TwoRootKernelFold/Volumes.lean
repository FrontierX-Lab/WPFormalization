import Papers.WP.Proof.Local.TwoRootKernelFold.Ratio
import Papers.WP.Proof.Combinatorics.CutBoundary.Volume

/-! The literal actual component volume in complete cusp-first root order,
then the two independent source vectors on one physical length array. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre WP.V5.Spectral
open WP.V5.Local.CutSlot WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.Stage1.CutBoundary
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairSourceWeight WP.V5.GenuineChildCut
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

/-- True actual root volume in complete SOURCE order, without dividing
out a root volume or replacing the two-source physical variables. -/
theorem actual_component_volume_cusp_first {n r k : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (lab : Fin k≃CarrierSide D c)
    (st : WP.Stable (D.genus c) (D.boundaryCount c))
    (x : Fin r→ℝ) (hx : ∀i,0≤x i) :
    wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)=
      wpVolume G (D.genus c) (cuspCount D c+k)
        (carrierBoundaryLengths (cuspCount D c) (fun i=>x (edgeOf D c lab i))):=by
  have hv:=actual_wp_volume_reindex P G (D.genus c) (cuspCount D c+k)
    (D.boundaryCount c) (D.boundaryLengths x c) (cuspFirstOrdering D c lab) st
    (D.boundaryLengths_nonneg x hx c)
  rw [boundary_lengths_cusp_first] at hv
  exact hv.symm

theorem independent_first_source_vector {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (a : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (sigma : Fin n→Fin (Fintype.card (Vertex p)+1)) (x : PositiveLengths r) :
    (firstSourceLengths p (positiveLengthEquiv e.symm x)).val=
      fun i=>x.val (edgeOf ((twoRootSkeleton p e).cutData a sigma)
        (selectedRoots p 0) (independentFirstLab p e a sigma) i):=by
  funext i
  change p.slotLengths (fun b=>(positiveLengthEquiv e.symm x).val (edgeLab p b)) (Fin.castAdd k2 i)=_
  rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
  rfl

theorem independent_second_source_vector {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (a : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (sigma : Fin n→Fin (Fintype.card (Vertex p)+1)) (x : PositiveLengths r) :
    (secondSourceLengths p (positiveLengthEquiv e.symm x)).val=
      fun i=>x.val (edgeOf ((twoRootSkeleton p e).cutData a sigma)
        (selectedRoots p 1) (independentSecondLab p e a sigma) i):=by
  funext i
  change p.slotLengths (fun b=>(positiveLengthEquiv e.symm x).val (edgeLab p b)) (Fin.natAdd k1 i)=_
  rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
  rfl

/-- Both actual root WP volumes use precisely the TWO literal prefix/
suffix source blocks of the SAME original physical vector. -/
theorem independent_root_volumes {n r k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (e : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))
    (a : Fin (Fintype.card (Vertex p)+1)→ℕ)
    (sigma : Fin n→Fin (Fintype.card (Vertex p)+1))
    (st : ∀c,WP.Stable (((twoRootSkeleton p e).cutData a sigma).genus c)
      (((twoRootSkeleton p e).cutData a sigma).boundaryCount c)) (x : PositiveLengths r) :
    wpVolume G (((twoRootSkeleton p e).cutData a sigma).genus (selectedRoots p 0))
      (((twoRootSkeleton p e).cutData a sigma).boundaryCount (selectedRoots p 0))
      (((twoRootSkeleton p e).cutData a sigma).boundaryLengths x.val (selectedRoots p 0))=
      wpVolume G (a (selectedRoots p 0))
        (cuspCount ((twoRootSkeleton p e).cutData a sigma) (selectedRoots p 0)+k1)
        (carrierBoundaryLengths (cuspCount ((twoRootSkeleton p e).cutData a sigma) (selectedRoots p 0))
          (firstSourceLengths p (positiveLengthEquiv e.symm x)).val) ∧
    wpVolume G (((twoRootSkeleton p e).cutData a sigma).genus (selectedRoots p 1))
      (((twoRootSkeleton p e).cutData a sigma).boundaryCount (selectedRoots p 1))
      (((twoRootSkeleton p e).cutData a sigma).boundaryLengths x.val (selectedRoots p 1))=
      wpVolume G (a (selectedRoots p 1))
        (cuspCount ((twoRootSkeleton p e).cutData a sigma) (selectedRoots p 1)+k2)
        (carrierBoundaryLengths (cuspCount ((twoRootSkeleton p e).cutData a sigma) (selectedRoots p 1))
          (secondSourceLengths p (positiveLengthEquiv e.symm x)).val):=by
  constructor
  · rw [independent_first_source_vector]
    exact actual_component_volume_cusp_first _ _ (independentFirstLab p e a sigma) (st _) x.val
      (fun i=>(x.property i).le)
  · rw [independent_second_source_vector]
    exact actual_component_volume_cusp_first _ _ (independentSecondLab p e a sigma) (st _) x.val
      (fun i=>(x.property i).le)

end WP.V5.Stage1.PairKernelFold
