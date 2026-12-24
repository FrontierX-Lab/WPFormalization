import Papers.WP.Proof.Geometry.ActualTrimmedVarianceRestriction.ComplexLeastSquaresMean

/-! The exact original average-centered variance on the actual trimmed
quotient is no larger than the variance of its SAME genuine old-caller
extension. Original finite area supplies both finite canonical measures. -/

noncomputable section

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut

theorem actual_trimmed_average_variance_le (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (hf : OrbitSurface.area Gamma univ ≠ ⊤)
    (F : Finset (Classes.Primitive Gamma))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Gamma ∘ (Classes.representative Gamma c).axis)
      (Ico 0 (Classes.length Gamma c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Gamma c) (Classes.trace Gamma d))
    (z : ℍ) (hz : z ∈ cutOpen Gamma F) (b : ℝ)
    (hb : ∀ c ∈ F, Classes.length Gamma c < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (u : Space (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) → ℂ)
    (hu : MemLp u 2 (canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)))
    (U : Space (pieceGroup Gamma F z) (pieceDomain Gamma F z) → ℂ)
    (hU : MemLp U 2 (canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)))
    (hEq : EqOn (domainPlaneLift (pieceGroup Gamma F z) (pieceDomain Gamma F z)
        (pieceDomain_interior_nonempty Gamma F z hz) U)
      (domainPlaneLift (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)
        (actual_trimmed_piece_interior_nonempty Gamma F hs hd z hz b hb hsmall) u)
      (planeInterior (actualTrimmedPieceDomain Gamma F z b))) :
    quotientCenteredSquareMass (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b) u
      (⨍ y, u y ∂canonicalArea (pieceGroup Gamma F z) (actualTrimmedPieceDomain Gamma F z b)) ≤
    quotientCenteredSquareMass (pieceGroup Gamma F z) (pieceDomain Gamma F z) U
      (⨍ y, U y ∂canonicalArea (pieceGroup Gamma F z) (pieceDomain Gamma F z)) := by
  let K := pieceGroup Gamma F z
  let C := pieceDomain Gamma F z
  let Cb := actualTrimmedPieceDomain Gamma F z b
  let : IsFiniteMeasure (canonicalArea K C) := ⟨by
    rw [canonicalArea_univ K C (pieceDomain_invariant Gamma F z) (pieceDomain_closed Gamma F z)]
    exact lt_top_iff_ne_top.mpr (pieceDomain_finite_area Gamma hf F z hz)⟩
  let : IsFiniteMeasure (canonicalArea K Cb) := ⟨by
    rw [actual_trimmed_piece_area_eq_original_mask Gamma F z b]
    exact measure_lt_top _ _⟩
  have heq := actual_quotient_trial_eq_ae Gamma F hs hd z hz b hb hsmall u hu U hU hEq
  rw [← quotient_variance_eq_average_mass K Cb u hu,
    ← quotient_variance_eq_average_mass K C U hU]
  exact actual_trimmed_least_square_variance_le Gamma F z b u U hU heq

end WP.V5.Stage1.FermiCollar
