import Papers.WP.Proof.Geometry.ActualFiniteCutCoreRetraction

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology unitInterval

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Topology.FiniteSupportedDeformations

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

/-- The entire original same-e closed support is inside the actual open component image. -/
theorem finiteCut_core_cusp_support_component
    (c : ParabolicCuspClass (pieceGroup Δ F z)) :
    closure (cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c) ⊆
      componentOrbitImage Δ F z := by
  have hreg : cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCoreDepth Δ F z hz) c ⊆
      cuspClassRegionAt (pieceGroup Δ F z) (finiteCutCuspDepth Δ F z hz / 2) c := by
    rw [cuspClassRegionAt_representative, cuspClassRegionAt_representative]
    rintro p ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    change dist x (((cuspClassPrimitive (pieceGroup Δ F z) c).val : SL(2, ℝ)) • x) <
      2 * (finiteCutCuspDepth Δ F z hz / 2)
    change dist x (((cuspClassPrimitive (pieceGroup Δ F z) c).val : SL(2, ℝ)) • x) <
      2 * finiteCutCoreDepth Δ F z hz at hx
    linarith [finiteCutCoreDepth_le_tail Δ F z hz]
  exact (closure_mono hreg).trans (finiteCut_closed_cusp_inside Δ F z hz c)

/-- The already constructed actual cusp map preserves U, not only its closure. -/
theorem finiteCutCuspDeformation_preserves_component
    (c : ParabolicCuspClass (pieceGroup Δ F z)) (t : I)
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hp : p.val ∈ componentOrbitImage Δ F z) :
    (finiteCutCuspDeformation Δ F z hz c (t, p)).val ∈ componentOrbitImage Δ F z :=
  cuspDeformation_preserves_set _ _ _ _ c _
    (finiteCut_core_cusp_support_component Δ F z hz c) t p.val hp

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

/-- The original finite composition preserves the actual U-image at every time. -/
theorem finiteCutCoreDeformation_preserves_component (t : I)
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hp : p.val ∈ componentOrbitImage Δ F z) :
    (finiteCutCoreDeformation Δ F z hz hf (t, p)).val ∈ componentOrbitImage Δ F z := by
  have hlist (l : List (ParabolicCuspClass (pieceGroup Δ F z))) :
      ∀ t : I, ∀ p : Space (pieceGroup Δ F z) (pieceDomain Δ F z),
        p.val ∈ componentOrbitImage Δ F z →
          (compose (finiteCutCuspDeformation Δ F z hz) l (t, p)).val ∈
            componentOrbitImage Δ F z := by
    induction l with
    | nil => exact fun _ _ hp => hp
    | cons c l ih =>
      intro t p hp
      rw [compose_cons]
      exact finiteCutCuspDeformation_preserves_component Δ F z hz c t _ (ih t p hp)
  exact hlist _ t p hp

/-- In particular, the unchanged original retraction endpoint is still in U. -/
theorem finiteCutCoreRetraction_preserves_component
    (p : Space (pieceGroup Δ F z) (pieceDomain Δ F z))
    (hp : p.val ∈ componentOrbitImage Δ F z) :
    (finiteCutCoreRetraction Δ F z hz hf p).val.val ∈ componentOrbitImage Δ F z :=
  finiteCutCoreDeformation_preserves_component Δ F z hz hf 1 p hp

end WP.Geometry.HyperbolicModel.FiniteCut
