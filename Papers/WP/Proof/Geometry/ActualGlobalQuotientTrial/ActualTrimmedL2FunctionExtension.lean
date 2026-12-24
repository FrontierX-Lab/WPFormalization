import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceArea
import Papers.WP.Proof.Geometry.ActualTrimmedPieceIdentification.ActualTrimmedPieceIsometry

/-! A genuine quotient L2 function on the SAME literal trimmed piece extends
by zero to the original caller, with exact pointwise recovery and L2. The real
canonical-area restriction and whole-point inclusion supply the transport. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

theorem actual_trimmed_L2_function_extension (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b))) :
    ∃ U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ,
      (∀ p, U (actualTrimmedPieceInclusion Gamma F z b p) = u p) ∧
      MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)) ∧
      (∀ q, closedPieceAmbientMap Gamma F z q ∉ actualTrimmedAmbient Gamma F b → U q = 0) := by
  classical
  let S := (closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b
  let e := actualTrimmedPieceHomeomorph Gamma F z b
  let U (q : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z)) : ℂ :=
    if h : q ∈ S then u (e.symm ⟨q, h⟩) else 0
  have hS : MeasurableSet S := by
    change MeasurableSet ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b)
    rw [← actualTrimmedPieceInclusion_range]
    exact (actualTrimmedPieceInclusion_range_closed Gamma F z b).measurableSet
  have hemb : MeasurableEmbedding (actualTrimmedPieceInclusion Gamma F z b) :=
    (MeasurableEmbedding.subtype_coe hS).comp e.measurableEmbedding
  have hU (p : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) :
      U (actualTrimmedPieceInclusion Gamma F z b p) = u p := by
    have hp : actualTrimmedPieceInclusion Gamma F z b p ∈ S := (e p).property
    change (if h : actualTrimmedPieceInclusion Gamma F z b p ∈ S then
      u (e.symm ⟨actualTrimmedPieceInclusion Gamma F z b p, h⟩) else 0) = u p
    rw [dite_eq_left hp]
    exact congrArg u (e.symm_apply_apply p)
  have hcomp : U ∘ actualTrimmedPieceInclusion Gamma F z b = u := funext hU
  have hrest : MemLp U 2 ((canonicalArea (pieceGroup Gamma F z)
      (pieceDomain Gamma F z)).restrict S) := by
    rw [← (actual_trimmed_piece_measurePreserving Gamma F z b).map_eq]
    apply hemb.memLp_map_measure_iff.mpr
    rwa [hcomp]
  have hzero (q : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z)) (hq : q ∉ S) : U q = 0 :=
    dite_eq_right hq
  refine ⟨U, hU, ?_, hzero⟩
  have hi := (memLp_indicator_iff_restrict hS).mpr hrest
  have he : S.indicator U = U := by
    funext q
    by_cases hq : q ∈ S
    · exact indicator_of_mem hq U
    · rw [indicator_of_notMem hq U, hzero q hq]
  rwa [he] at hi

end WP.V5.Stage1.FermiCollar
