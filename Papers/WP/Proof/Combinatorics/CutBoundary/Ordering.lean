import Papers.WP.Proof.Local.CutSlot.MirzakhaniCut
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.V5.Stage1.CutBoundary
open WP.External WP.V5.Local.CutSlot WP.Task2.CoefficientsWindows
open scoped BigOperators

variable {n r k : ℕ} (D : MulticurveCutData n r) (v : Fin D.components)
  (lab : Fin k ≃ CarrierSide D v)

def cuspEnumeration : {i : Fin n // D.cuspVertex i=v} ≃ Fin (cuspCount D v) :=
  Fintype.equivFinOfCardEq (cuspCount_eq D v).symm

/-- Explicit ACTUAL boundary reordering: prescribed physical sides first,
then all original labelled cusps. It is a complete bijection, not an injection. -/
def boundaryOrdering : Fin (k+cuspCount D v) ≃ Fin (D.boundaryCount v) :=
  finSumFinEquiv.symm |>.trans
    (Equiv.sumCongr lab (cuspEnumeration D v).symm) |>.trans
    (Equiv.sumComm _ _) |>.trans (Fintype.equivFin (D.Boundary v))

def physicalSlotLengths (x : Fin r → ℝ) : Fin k → ℝ := fun i => x (edgeOf D v lab i)

theorem boundaryOrdering_side (i : Fin k) :
    boundaryOrdering D v lab (Fin.castAdd (cuspCount D v) i)=
      (Fintype.equivFin (D.Boundary v)) (Sum.inr (lab i)) := by
  change (Fintype.equivFin (D.Boundary v))
    (Equiv.sumComm _ _ ((Equiv.sumCongr lab (cuspEnumeration D v).symm)
      (finSumFinEquiv.symm (Fin.castAdd (cuspCount D v) i))))=_
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem boundaryOrdering_cusp (i : Fin (cuspCount D v)) :
    boundaryOrdering D v lab (Fin.natAdd k i)=
      (Fintype.equivFin (D.Boundary v)) (Sum.inl ((cuspEnumeration D v).symm i)) := by
  change (Fintype.equivFin (D.Boundary v))
    (Equiv.sumComm _ _ ((Equiv.sumCongr lab (cuspEnumeration D v).symm)
      (finSumFinEquiv.symm (Fin.natAdd k i))))=_
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- No edge is forgotten: a loop supplies its same physical length at both
incident slots; every original cusp is exactly zero. -/
theorem boundary_lengths_ordered (x : Fin r → ℝ) :
    (D.boundaryLengths x v) ∘ boundaryOrdering D v lab =
      extendBoundaryLengths (k+cuspCount D v) (physicalSlotLengths D v lab x) := by
  rw [WP.V5.CoefficientsVolume.extended_lengths_append]
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [Function.comp_apply,boundaryOrdering_side,MulticurveCutData.boundaryLengths,physicalSlotLengths,edgeOf]
  · simp [Function.comp_apply,boundaryOrdering_cusp,MulticurveCutData.boundaryLengths]

theorem actual_boundary_lengths_nonneg (x : Fin r → ℝ) (hx : ∀ e, 0 ≤ x e) :
    ∀ i, 0 ≤ D.boundaryLengths x v i := by
  intro i
  unfold MulticurveCutData.boundaryLengths
  split
  · exact le_refl 0
  · exact hx _

end WP.V5.Stage1.CutBoundary
