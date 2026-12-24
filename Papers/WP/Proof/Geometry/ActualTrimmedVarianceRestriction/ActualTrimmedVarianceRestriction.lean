import Papers.WP.Proof.Geometry.ActualTrimmedVarianceRestriction.ActualQuotientTrialAE

/-! Actual centered L2 masses and their infimum over complex centers are
computed with the SAME canonical hyperbolic area. Restriction of the genuine
extension decreases every centered mass, hence its true least variance. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

def quotientCenteredSquareMass (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma]
    [IsCancelSMul Gamma ℍ] (C : Set ℍ) (u : Space Gamma C → ℂ) (c : ℂ) : ℝ≥0∞ :=
  ∫⁻ p, ENNReal.ofReal (‖u p - c‖ ^ 2) ∂canonicalArea Gamma C

def quotientLeastSquareVariance (Gamma : Subgroup SL(2, ℝ)) [DiscreteTopology Gamma]
    [IsCancelSMul Gamma ℍ] (C : Set ℍ) (u : Space Gamma C → ℂ) : ℝ≥0∞ :=
  ⨅ c : ℂ, quotientCenteredSquareMass Gamma C u c

theorem actual_trimmed_centered_square_mass_le (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (hU : MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (heq : U ∘ actualTrimmedPieceInclusion Gamma F z b =ᵐ[canonicalArea
      (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)] u)
    (c : ℂ) :
    quotientCenteredSquareMass (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) u c ≤
      quotientCenteredSquareMass (pieceGroup Gamma F z) (pieceDomain Gamma F z) U c := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let Cb := actualTrimmedPieceDomain Gamma F z b
  let f := fun p : Space K C => ENNReal.ofReal (‖U p - c‖ ^ 2)
  have hm : AEMeasurable f (canonicalArea K C) :=
    ((hU.aestronglyMeasurable.aemeasurable.sub_const c).norm.pow_const 2).ennreal_ofReal
  have hmp := actual_trimmed_piece_measurePreserving Gamma F z b
  have he : (∫⁻ p, f (actualTrimmedPieceInclusion Gamma F z b p) ∂canonicalArea K Cb) =
      ∫⁻ p, f p ∂(canonicalArea K C).restrict
        ((closedPieceAmbientMap Gamma F z) ⁻¹' actualTrimmedAmbient Gamma F b) := by
    rw [← hmp.map_eq]
    apply (lintegral_map' _ hmp.measurable.aemeasurable).symm
    rw [hmp.map_eq]
    exact hm.mono_measure Measure.restrict_le_self
  calc
    _ = ∫⁻ p, f (actualTrimmedPieceInclusion Gamma F z b p) ∂canonicalArea K Cb := by
      apply lintegral_congr_ae
      filter_upwards [heq] with p hp
      exact congrArg (fun w : ℂ => ENNReal.ofReal (‖w - c‖ ^ 2)) hp.symm
    _ ≤ _ := he.trans_le (lintegral_mono' Measure.restrict_le_self le_rfl)

theorem actual_trimmed_least_square_variance_le (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (b : ℝ)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (hU : MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (heq : U ∘ actualTrimmedPieceInclusion Gamma F z b =ᵐ[canonicalArea
      (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)] u) :
    quotientLeastSquareVariance (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) u ≤
      quotientLeastSquareVariance (pieceGroup Gamma F z) (pieceDomain Gamma F z) U :=
  iInf_mono fun c => actual_trimmed_centered_square_mass_le Gamma F z b u U hU heq c

end WP.V5.Stage1.FermiCollar
