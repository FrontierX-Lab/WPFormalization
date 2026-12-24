import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualFiniteTrimmedArea
import Papers.WP.Proof.Geometry.ActualFiniteCutComponents

/-! The trimmed piece is the actual original child-domain intersected with
exactly the preimage of the existing ambient collar-complement mask. Its
closedness and deck invariance are proved, not a Neumann realization. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

def actualTrimmedPieceDomain (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ) : Set ℍ :=
  pieceDomain Gamma F z ∩ OrbitSurface.projection Gamma ⁻¹' actualTrimmedAmbient Gamma F b

theorem actualTrimmedPieceDomain_closed (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ) :
    IsClosed (actualTrimmedPieceDomain Gamma F z b) :=
  (pieceDomain_closed Gamma F z).inter
    ((actualRemovedCollars_open Gamma F b).isClosed_compl.preimage
      (OrbitSurface.continuous_projection Gamma))

theorem actualTrimmedPieceDomain_invariant (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ) :
    Invariant (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) := by
  intro gamma x hx
  refine ⟨pieceDomain_invariant Gamma F z gamma x hx.1, ?_⟩
  let d : Gamma := ⟨gamma.val, pieceGroup_le Gamma F z gamma.property⟩
  change OrbitSurface.projection Gamma (d • x) ∈ actualTrimmedAmbient Gamma F b
  rw [OrbitSurface.projection_smul]
  exact hx.2

theorem actualTrimmedPieceDomain_subset (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ) :
    actualTrimmedPieceDomain Gamma F z b ⊆ pieceDomain Gamma F z := inter_subset_left

theorem mem_actualTrimmedPieceDomain_interior (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)
    {x : ℍ} (hx : x ∈ interior (pieceDomain Gamma F z))
    (hp : OrbitSurface.projection Gamma x ∈ interior (actualTrimmedAmbient Gamma F b)) :
    x ∈ interior (actualTrimmedPieceDomain Gamma F z b) := by
  rw [actualTrimmedPieceDomain, interior_inter]
  refine ⟨hx, ?_⟩
  exact mem_interior.mpr ⟨OrbitSurface.projection Gamma ⁻¹'
    interior (actualTrimmedAmbient Gamma F b),
    preimage_mono interior_subset,
    isOpen_interior.preimage (OrbitSurface.continuous_projection Gamma), hp⟩

end WP.V5.Stage1.FermiCollar
