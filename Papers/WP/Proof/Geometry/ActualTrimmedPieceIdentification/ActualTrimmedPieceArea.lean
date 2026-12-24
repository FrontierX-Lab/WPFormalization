import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceInclusion

/-! The trimmed quotient's canonical area is exactly the restriction of
the original caller's canonical area by the SAME original ambient mask.
This is an actual measure-preserving identification, not a numerical bound. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)

theorem actual_trimmed_piece_measurePreserving :
    MeasurePreserving (actualTrimmedPieceInclusion Gamma F z b)
      (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b))
      ((canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)).restrict
        ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b)) := by
  rw [← actualTrimmedPieceInclusion_range]
  have hm := (actualTrimmedPieceInclusion_continuous Gamma F z b).measurable
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS,
    canonicalArea_apply _ _ (actualTrimmedPieceDomain_invariant Gamma F z b)
      (actualTrimmedPieceDomain_closed Gamma F z b),
    Measure.restrict_apply hS,
    canonicalArea_apply _ _ (pieceDomain_invariant Gamma F z) (pieceDomain_closed Gamma F z)]
  congr 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨actualTrimmedPieceInclusion Gamma F z b p, ⟨hp, ⟨p, rfl⟩⟩, rfl⟩
  · rintro ⟨p, ⟨hp, r, hr⟩, rfl⟩
    refine ⟨r, ?_, ?_⟩
    · change actualTrimmedPieceInclusion Gamma F z b r ∈ S
      rwa [hr]
    · exact congrArg Subtype.val hr

theorem actual_trimmed_piece_area_eq_original_mask :
    canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) univ =
      canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b) := by
  have h := actual_trimmed_piece_measurePreserving Gamma F z b
  have he := congrArg (fun mu => mu univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter] at he
  exact he

theorem actual_original_mask_L2_pullback
    (u : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (hu : MemLp u 2 ((canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)).restrict
      ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b))) :
    MemLp (u ∘ actualTrimmedPieceInclusion Gamma F z b) 2
      (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) :=
  hu.comp_measurePreserving (actual_trimmed_piece_measurePreserving Gamma F z b)

end WP.V5.Stage1.FermiCollar
