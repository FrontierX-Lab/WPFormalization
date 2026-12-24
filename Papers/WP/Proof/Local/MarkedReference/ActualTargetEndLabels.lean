import Papers.WP.Proof.Local.MarkedReference.ActualCuspLabels
import Papers.WP.Proof.Local.MarkedReference.ActualBoundaryLabels

/-! The original target numbering of cusp and physical labels is
the exact original numbering on the compact cut. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreEnds WP.V5.Local.CoreMarking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
variable (hD : pieceGroup Δ F z = l.group)
variable (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))
variable {a k : ℕ} (Q : PeripheralSystem Γ a) (B : BoundarySystem Γ k)

/-- Cusps occupy the initial reference labels, and physical boundary
axes occupy the trailing reference labels. -/
def actualTargetEndLabels : Fin (a+k) ≃ markedIndex Δ F z :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (labelledCutCuspEquiv Δ F z Γ l hD Q)
    (labelledCutBoundaryEquiv Δ F z Γ l hD hC B)).trans (Equiv.sumComm _ _))

/-- Both groups of original labels retain the actual original primitive
generator in the actual compact core. -/
theorem actualTargetEndLabels_generators :
    let E := actualTargetEndLabels Δ F z Γ l hD hC Q B
    (∀ i : Fin a, pslConjugateOrInverse
      (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (E (Fin.castAdd k i))).generator
      (Q.generator i)) ∧
    (∀ i : Fin k, pslConjugateOrInverse
      (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (E (Fin.natAdd a i))).generator
      (B.axis i).deck) := by
  dsimp only [actualTargetEndLabels,Equiv.trans_apply]
  constructor
  · intro i
    rw [finSumFinEquiv_symm_apply_castAdd]
    exact labelledCutCusp_generator Δ F hs hd z hz Γ l hD hC Q i
  · intro i
    rw [finSumFinEquiv_symm_apply_natAdd]
    exact labelledCutBoundary_generator Δ F hs hd z hz Γ l hD hC B i

end WP.V5.Local.MarkedReference
