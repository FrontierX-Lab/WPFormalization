import Papers.WP.Proof.Geometry.ActualTrimmedWeakEnergy.ActualTrimmedPieceDomain

/-! The actual trimmed-domain quotient is identified with the literal
collar-complement subset of the SAME original closed caller piece. Both
sides use the original orbit projection, rather than an abstract model. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)

def actualTrimmedPieceInclusion :
    Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) →
      Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) :=
  fun q => ⟨q.val, (image_mono (actualTrimmedPieceDomain_subset Gamma F z b)) q.property⟩

omit [IsCancelSMul Gamma ℍ] in
theorem actualTrimmedPieceInclusion_val
    (q : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) :
    (actualTrimmedPieceInclusion Gamma F z b q).val = q.val := rfl

omit [IsCancelSMul Gamma ℍ] in
theorem actualTrimmedPieceInclusion_injective :
    Function.Injective (actualTrimmedPieceInclusion Gamma F z b) := by
  intro p q he
  exact Subtype.ext (congrArg
    (fun r : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) => r.val) he)

omit [IsCancelSMul Gamma ℍ] in
theorem actualTrimmedPieceInclusion_continuous :
    Continuous (actualTrimmedPieceInclusion Gamma F z b) :=
  continuous_subtype_val.subtype_mk _

omit [IsCancelSMul Gamma ℍ] in
theorem actualTrimmedPieceInclusion_range :
    range (actualTrimmedPieceInclusion Gamma F z b) =
      (closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨x, hx, he⟩ := p.property
    change ambientMap Gamma F z p.val ∈ actualTrimmedAmbient Gamma F b
    rw [← he, ambientMap_project]
    exact hx.2
  · intro hq
    obtain ⟨x, hx, he⟩ := q.property
    have hxmask : OrbitSurface.projection Gamma x ∈ actualTrimmedAmbient Gamma F b := by
      change ambientMap Gamma F z q.val ∈ actualTrimmedAmbient Gamma F b at hq
      rwa [← he, ambientMap_project] at hq
    refine ⟨⟨q.val, ⟨x, ⟨hx, hxmask⟩, he⟩⟩, ?_⟩
    exact Subtype.ext rfl

omit [IsCancelSMul Gamma ℍ] in
theorem actualTrimmedPieceInclusion_range_closed :
    IsClosed (range (actualTrimmedPieceInclusion Gamma F z b)) := by
  rw [actualTrimmedPieceInclusion_range]
  exact (actualRemovedCollars_open Gamma F b).isClosed_compl.preimage
    (closedPieceAmbientMap_continuous Gamma F z)

end WP.V5.Stage1.FermiCollar
