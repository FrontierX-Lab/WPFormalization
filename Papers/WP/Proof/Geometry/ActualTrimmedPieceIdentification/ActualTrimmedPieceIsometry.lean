import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceInclusion

/-! The actual trimmed-domain carrier is the literal metric subspace of the
original closed piece selected by the SAME ambient mask. The inverse is a
true whole-point isometry, not an assumed source-model identification. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)

theorem actualTrimmedPieceInclusion_isEmbedding :
    Topology.IsEmbedding (actualTrimmedPieceInclusion Gamma F z b) := by
  apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
  exact Topology.IsEmbedding.subtypeVal

def actualTrimmedPieceHomeomorph :
    Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) ≃ₜ
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b) :=
  (actualTrimmedPieceInclusion_isEmbedding Gamma F z b).toHomeomorph.trans
    (Homeomorph.setCongr (actualTrimmedPieceInclusion_range Gamma F z b))

def actualTrimmedPieceIsometry :
    Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) ≃ᵢ
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b) where
  toEquiv := (actualTrimmedPieceHomeomorph Gamma F z b).toEquiv
  isometry_toFun := fun _ _ => rfl

theorem actualTrimmedPieceIsometry_value
    (q : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) :
    ((actualTrimmedPieceIsometry Gamma F z b q).val).val = q.val := rfl

end WP.V5.Stage1.FermiCollar
