import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRankZeroCut

/-! The unique child of an empty cut has the parent's original genus and
all original cusp labels. Its finite boundary indexing specifies the
actual fixed permutation to the original cusp order. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicCusps

/-- All of the original boundary labels of the sole child are cusps. -/
def emptyCutCuspBoundaryEquiv (g n : ℕ) (c : Fin (emptyCutDescriptor g n).components) :
    Fin n ≃ (emptyCutDescriptor g n).Boundary c where
  toFun i := Sum.inl ⟨i,by
    change (0 : Fin 1) = c
    exact Subsingleton.elim _ _⟩
  invFun
    | Sum.inl j => j.val
    | Sum.inr e => e.val.1.elim0
  left_inv _ := rfl
  right_inv := by
    rintro (j | e)
    · rfl
    · exact e.val.1.elim0

/-- The complete child has all and only the ambient cusp slots. -/
theorem emptyCutDescriptor_boundaryCount (g n : ℕ) (c : Fin (emptyCutDescriptor g n).components) :
    (emptyCutDescriptor g n).boundaryCount c = n := by
  simpa only [MulticurveCutData.boundaryCount,Fintype.card_fin] using
    (Fintype.card_congr (emptyCutCuspBoundaryEquiv g n c)).symm

/-- There is no positive boundary length anywhere on the true empty cut. -/
theorem emptyCutDescriptor_boundaryLengths (g n : ℕ) (c : Fin (emptyCutDescriptor g n).components)
    (x : Fin 0 → ℝ) : (emptyCutDescriptor g n).boundaryLengths x c = fun _ => 0 := by
  funext i
  unfold MulticurveCutData.boundaryLengths
  cases h : (Fintype.equivFin ((emptyCutDescriptor g n).Boundary c)).symm i with
  | inl j => rfl
  | inr j => exact j.val.1.elim0

end WP.V5.GenuineChildCut
