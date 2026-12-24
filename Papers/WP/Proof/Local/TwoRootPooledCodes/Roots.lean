import Papers.WP.Proof.Local.TwoRootPooledCodes.Coordinates
import Papers.WP.Proof.Local.TwoRootCatalogue.Catalogue

/-! Pool the two original roots INSIDE one original catalogue sum, after
the complete joint genus/cusp allocation change. No physical-label
surjectivity or independently multiplied one-root pattern is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical ENNReal
namespace WP.V5.Stage1.PooledPair
open WP.External WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.Stage1.JointMatching WP.V5.Stage1.TwoRootSkeleton
open WP.V5.Stage1.RootedMatchingIndex
variable {n r k1 k2 : ℕ} (D : MulticurveCutData n r) (p : SlotPattern (k1+k2))

/-- A two-element root function is recovered exactly from its two values. -/
theorem two_root_function_eta (rho : Fin 2→Fin D.components) :
    (fun i : Fin 2=>if i=0 then rho 0 else rho 1)=rho:=by
  funext i
  fin_cases i <;> rfl

/-- All actual ordered root preimages, joint allocations and one physical
edge order are rearranged before applying the original full-index law. -/
theorem pooled_code_matching_tsum
    (weight : ((Fin (Fintype.card (Vertex p)+1)→ℕ)×
        (Fin n→Fin (Fintype.card (Vertex p)+1)))→
      (Fin r≃Fin (Fintype.card (SlotPattern.Edge p)))→ℝ≥0∞) :
    (∑'rho : Fin 2→Fin D.components,
      ∑'M : NormalMatching D (rho 0) (rho 1) p,
        weight (completeAllocationMatchingEquiv D (rho 0) (rho 1) p M).1
          (completeAllocationMatchingEquiv D (rho 0) (rho 1) p M).2.1)=
      ∑'a,∑'e,∑'rho : Fin 2→Fin D.components,
        ∑'_I : RootedMatching D ((twoRootSkeleton p e).cutData a.1 a.2)
          rho (selectedRoots p),weight a e:=by
  calc
    _=(∑'rho : Fin 2→Fin D.components,∑'a,∑'e,
        ∑'_I : RootedMatching D ((twoRootSkeleton p e).cutData a.1 a.2)
          (fun i : Fin 2=>if i=0 then rho 0 else rho 1) (selectedRoots p),weight a e):=by
      apply tsum_congr
      intro rho
      exact complete_allocation_matching_tsum D (rho 0) (rho 1) p weight
    _=(∑'a,∑'e,∑'rho : Fin 2→Fin D.components,
        ∑'_I : RootedMatching D ((twoRootSkeleton p e).cutData a.1 a.2)
          (fun i : Fin 2=>if i=0 then rho 0 else rho 1) (selectedRoots p),weight a e):=by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro a
      rw [ENNReal.tsum_comm]
    _=_:=by
      apply tsum_congr
      intro a
      apply tsum_congr
      intro e
      apply tsum_congr
      intro rho
      rw [two_root_function_eta D rho]

end WP.V5.Stage1.PooledPair
