import Papers.WP.Proof.Geometry.ActualFourMarkedLogCutInNodeChart
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicInfinityPair
import Papers.WP.Proof.Geometry.ActualFourMarkedLogarithmicNativeResidues

/-! The two actual local logarithmic section equations generate the original
node ideal on all nine original affine opens. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open WP.Geometry.GlobalFourMarked WP.Geometry.OriginalMarkedCartier
open WP.Geometry.ConicNativeExt WP.Geometry.NativeExtWhole

namespace WP.Geometry.GlobalConormal

variable (K : Type) [Field K]

private theorem originalLogCutCoefficient_span_other (i j : Fin 3) (h : i ≠ 0 ∨ j ≠ 2) :
    Ideal.span {originalLogCutCoefficient K i j false, originalLogCutCoefficient K i j true}
      = ⊤ := by
  fin_cases j
  · exact complementaryLogPatchForms_span_infinity K i false
  · exact complementaryLogPatchForms_span_infinity K i true
  · have hi : i ≠ 0 := h.resolve_right (fun hj => hj rfl)
    have hZ := complementaryLogPatchForms_span_Z K i
    dsimp only at hZ
    rw [ite_eq_right hi] at hZ
    exact hZ

/-- The actual kernel readout expressed in the input ring of its chosen affine chart. -/
theorem originalLogNode_globalIdeal_chart_coefficients (i j : Fin 3) :
    ((globalFourMarkedLogNode K).ker.comap (originalLogCutChart K i j)).ideal
        ⟨⊤, isAffineOpen_top (Spec (nativeRing K j))⟩ =
      (Ideal.span {originalLogCutCoefficient K i j false,
        originalLogCutCoefficient K i j true}).comap
        (Scheme.ΓSpecIso (nativeRing K j)).hom.hom := by
  by_cases h : i = 0 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := h
    change ((globalFourMarkedLogNode K).ker.comap (originalLogNodeChart K)).ideal
        ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (markedZRing K)))⟩ = _
    rw [originalLogNode_globalIdeal_Z_top, complementaryLogCoefficients_span]
    have hSpan :
        Ideal.span {originalLogCutCoefficient K 0 2 false, originalLogCutCoefficient K 0 2 true} =
          Ideal.span {zCoordinate K 0, zCoordinate K 1} :=
      complementaryLogPatchForms_span_Z K 0
    rw [hSpan]
    rfl
  · have ho : i ≠ 0 ∨ j ≠ 2 := by
      by_cases hi : i = 0
      · exact Or.inr (fun hj => h ⟨hi, hj⟩)
      · exact Or.inl hi
    rw [originalLogNode_globalIdeal_otherCharts K i j ho, Scheme.IdealSheafData.ideal_top,
      originalLogCutCoefficient_span_other K i j ho, Ideal.comap_top]
    rfl

end WP.Geometry.GlobalConormal
