import Papers.WP.Proof.Local.TwoRootCodeFibres.Source

/-! ALL normal joint codes are reindexed by two independently fixed root
genera, the complete target cusp map, one edge order and whole root matchings. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
namespace WP.V5.Stage1.JointCodeFibres
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootNominal WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.PairAllocation WP.V5.Stage1.RootedMatchingIndex
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
  (p : SlotPattern (k1+k2))

/-- Complete BOTH-direction normal-code equivalence, preserving the WHOLE
cut data and matching fibre. Each exterior genus and original cusp label
is summed once. The auxiliary contraction is not given a WP model. -/
def allAllocationMatchingEquiv : NormalMatching D c d p≃
    (Σa : ({h : Fin (Fintype.card (Vertex p)+1)→ℕ //
      h (Fin.castSucc (root p))=D.genus c ∧ h (Fin.last (Fintype.card (Vertex p)))=D.genus d}×
        (Fin n→Fin (Fintype.card (Vertex p)+1))),
      Σe : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
        RootedMatching D ((twoRootSkeleton p e).cutData a.1.val a.2)
          (fun i : Fin 2=>if i=0 then c else d) (selectedRoots p)):=
  (sourceAllocationMatchingEquiv D c d p).trans
    (Equiv.sigmaCongr (normalAllocationEquiv p (D.genus c) (D.genus d)) (fun _=>Equiv.refl _))

/-- Arbitrary actual NN weights can be transported to the COMPLETE
allocation/edge/matching universe before any numeric estimate. -/
theorem whole_code_allocation_tsum
    (f : (Σa : ({h : Fin (Fintype.card (Vertex p)+1)→ℕ //
      h (Fin.castSucc (root p))=D.genus c ∧ h (Fin.last (Fintype.card (Vertex p)))=D.genus d}×
        (Fin n→Fin (Fintype.card (Vertex p)+1))),
      Σe : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
        RootedMatching D ((twoRootSkeleton p e).cutData a.1.val a.2)
          (fun i : Fin 2=>if i=0 then c else d) (selectedRoots p))→ℝ≥0∞) :
    (∑'M : NormalMatching D c d p,f (allAllocationMatchingEquiv D c d p M))=∑'a,f a:=
  Equiv.tsum_eq (allAllocationMatchingEquiv D c d p) f

end WP.V5.Stage1.JointCodeFibres
