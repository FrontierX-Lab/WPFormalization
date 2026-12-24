import Papers.WP.Proof.Local.TwoCarrierFixedRootTypes.Types
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
namespace WP.V5.Stage1.PairFixedTypes
open WP.External WP.V5.Local WP.V5.SourceUnbox WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.FullJointMatching

/-- Each original exterior matching transports the two literal physical
root types to their SAME decoded genus/cusp allocation. -/
theorem normal_matching_types {n r k1 k2:ℕ}(D:MulticurveCutData n r)
    (roots:Fin 2→Fin D.components)(p:SlotPattern (k1+k2))
    (M:NormalMatching D (roots 0) (roots 1) p)(h a:Fin 2→ℕ):
    Matches D roots h a↔
      Matches ((twoRootSkeleton p (completeAllocationMatchingEquiv D (roots 0) (roots 1) p M).2.1).cutData
        (completeAllocationMatchingEquiv D (roots 0) (roots 1) p M).1.1
        (completeAllocationMatchingEquiv D (roots 0) (roots 1) p M).1.2)
        (selectedRoots p) h a:=by
  let N:=completeAllocationMatchingEquiv D (roots 0) (roots 1) p M
  exact matches_isomorphism D _ N.2.2.val roots (selectedRoots p)
    (by
      intro i
      fin_cases i
      · simpa using N.2.2.property (0:Fin 2)
      · simpa using N.2.2.property (1:Fin 2)) h a

/-- The b=0 branch retains both independent genera and the identity
order of the two roots. Cusp labels are the actual original labels. -/
theorem empty_matching_types {n r k1 k2:ℕ}(D:MulticurveCutData n r)
    (roots:Fin 2→Fin D.components)(p:FullSlotPattern (k1+k2))(hp:p.blocks=∅)
    (M:EmptyMatching D (roots 0) (roots 1) p hp)(h a:Fin 2→ℕ):
    Matches D roots h a↔
      Matches (emptyNominalCut p hp M.2.1 (D.genus (roots 0)) (D.genus (roots 1)) M.1)
        (fun i:Fin 2=>i) h a:=by
  exact matches_isomorphism D _ M.2.2.val roots (fun i:Fin 2=>i)
    (by
      intro i
      fin_cases i
      · exact M.2.2.property.1
      · exact M.2.2.property.2) h a

end WP.V5.Stage1.PairFixedTypes
