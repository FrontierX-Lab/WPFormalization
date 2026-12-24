import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceInclusion
import Papers.WP.Proof.Geometry.ActualNeumannRepresentative.DomainRepresentative

/-! Actual child-orbit equality transports the literal trimmed INTERIOR,
not merely its total area. The original and trimmed domain projections agree
through the whole-point inclusion at every genuine trimmed-domain point. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_trimmed_projection_triangle (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)
    (base : pieceDomain Gamma F z) (baseTrim : actualTrimmedPieceDomain Gamma F z b)
    (x : ℍ) (hx : x ∈ actualTrimmedPieceDomain Gamma F z b) :
    actualTrimmedPieceInclusion Gamma F z b
      (projection (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) baseTrim x) =
        projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base x := by
  apply Subtype.ext
  change (projection (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) baseTrim x).val =
    (projection (pieceGroup Gamma F z) (pieceDomain Gamma F z) base x).val
  rw [projection_val_of_mem _ _ baseTrim x hx,
    projection_val_of_mem _ _ base x (actualTrimmedPieceDomain_subset Gamma F z b hx)]

theorem actual_trimmed_interior_projection_transport (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)
    (baseTrim : actualTrimmedPieceDomain Gamma F z b) (x y : ℍ)
    (hx : x ∈ interior (actualTrimmedPieceDomain Gamma F z b))
    (he : OrbitSurface.projection (pieceGroup Gamma F z) y =
      OrbitSurface.projection (pieceGroup Gamma F z) x) :
    y ∈ interior (actualTrimmedPieceDomain Gamma F z b) ∧
      projection (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) baseTrim y =
        projection (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) baseTrim x := by
  let K := pieceGroup Gamma F z
  let C := actualTrimmedPieceDomain Gamma F z b
  have hxi : OrbitSurface.projection K x ∈ interior (imageDomain K C) := by
    change x ∈ OrbitSurface.projection K ⁻¹' interior (imageDomain K C)
    rw [preimage_interior K C (actualTrimmedPieceDomain_invariant Gamma F z b)]
    exact hx
  have hy : y ∈ interior C := by
    rw [← preimage_interior K C (actualTrimmedPieceDomain_invariant Gamma F z b)]
    change OrbitSurface.projection K y ∈ interior (imageDomain K C)
    rwa [he]
  refine ⟨hy, ?_⟩
  apply Subtype.ext
  rw [projection_val_of_mem _ _ baseTrim y (interior_subset hy),
    projection_val_of_mem _ _ baseTrim x (interior_subset hx)]
  exact he

end WP.V5.Stage1.FermiCollar
