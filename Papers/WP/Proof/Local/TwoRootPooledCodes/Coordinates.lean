import Papers.WP.Proof.Local.TwoRootCodeFibres.Allocations

/-! Remove only genus equations already FORCED by the actual complete
isomorphism. This permits the sum over the two actual root preimages to be
taken inside one original catalogue normalization. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
namespace WP.V5.Stage1.PooledPair
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.RootedMatchingIndex WP.V5.Stage1.JointCodeFibres
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (c d : Fin D.components)
  (p : SlotPattern (k1+k2))

/-- Each literal root genus is recovered from the complete isomorphism;
no genus family is enlarged by removing its redundant proof. -/
def completeAllocationMatchingEquiv : NormalMatching D c d p≃
    (Σa : ((Fin (Fintype.card (Vertex p)+1)→ℕ)×
        (Fin n→Fin (Fintype.card (Vertex p)+1))),
      Σe : Fin r≃Fin (Fintype.card (SlotPattern.Edge p)),
        RootedMatching D ((twoRootSkeleton p e).cutData a.1 a.2)
          (fun i : Fin 2=>if i=0 then c else d) (selectedRoots p)):=
  (allAllocationMatchingEquiv D c d p).trans
    {toFun:=by
       rintro ⟨⟨⟨h,hg⟩,sigma⟩,e,I,hI⟩
       exact ⟨(h,sigma),e,I,hI⟩
     invFun:=by
       rintro ⟨⟨h,sigma⟩,e,I,hI⟩
       have h0 : h (Fin.castSucc (root p))=D.genus c:=by
         have hIc : I.vertexEquiv c=Fin.castSucc (root p):=hI 0
         have hgen:=I.genus_eq c
         rw [hIc] at hgen
         exact hgen
       have h1 : h (Fin.last (Fintype.card (Vertex p)))=D.genus d:=by
         have hId : I.vertexEquiv d=Fin.last (Fintype.card (Vertex p)):=hI 1
         have hgen:=I.genus_eq d
         rw [hId] at hgen
         exact hgen
       exact ⟨(⟨h,⟨h0,h1⟩⟩,sigma),e,I,hI⟩
     left_inv:=by rintro ⟨⟨⟨h,hg⟩,sigma⟩,e,I,hI⟩;rfl
     right_inv:=by rintro ⟨⟨h,sigma⟩,e,I,hI⟩;rfl}

/-- Exact unrestricted-allocation form, still with the same whole matching
fibre. It removes proof redundancy, not any cusp or genus restriction. -/
theorem complete_allocation_matching_tsum
    (weight : ((Fin (Fintype.card (Vertex p)+1)→ℕ)×
        (Fin n→Fin (Fintype.card (Vertex p)+1)))→
      (Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))→ℝ≥0∞) :
    (∑'M : NormalMatching D c d p,
      weight (completeAllocationMatchingEquiv D c d p M).1
        (completeAllocationMatchingEquiv D c d p M).2.1)=
      ∑'a,∑'e,∑'_I : RootedMatching D ((twoRootSkeleton p e).cutData a.1 a.2)
        (fun i : Fin 2=>if i=0 then c else d) (selectedRoots p),weight a e:=by
  have h:=Equiv.tsum_eq (completeAllocationMatchingEquiv D c d p)
    (fun M=>weight M.1 M.2.1)
  simpa only [ENNReal.tsum_sigma'] using h

end WP.V5.Stage1.PooledPair
