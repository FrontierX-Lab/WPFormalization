import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSignedMarkedCuspAtlas
import Papers.WP.Proof.Local.GenuineCutModuli.ParabolicFrameOrientation
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive

/-! At a positively marked point the chosen native atlas has the same
literal oriented peripheral words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicCusps

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}

private theorem positive_parabolic_inverse_exclusion {a : PSL2} (ha : PositiveParabolicPSL a) :
    ¬ PositiveParabolicPSL a⁻¹ := by
  intro hi
  obtain ⟨A,rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨F,hF⟩ := positiveParabolicPSL_unit_frame A ha
  have hAi : PositiveParabolicPSL (QuotientGroup.mk A⁻¹ : PSL2) := by
    change PositiveParabolicPSL ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) A⁻¹)
    rw [map_inv]
    exact hi
  obtain ⟨G,hG⟩ := positiveParabolicPSL_unit_frame A⁻¹ hAi
  have hSign := signed_parabolic_frames_conjugate_same_sign F G A⁻¹ A⁻¹ 1 (-1) 1 (by norm_num)
    (signed_parabolic_frame_inverse F A 1 hF) hG (by simp)
  norm_num at hSign

/-- On a positively marked point the signed atlas choice carries the
literal original oriented generators, with their original cusp labels. -/
theorem actual_signed_marked_cusp_peripheral_eq_of_positive
    (ρ : FN.MarkedRepresentation P) (C : LabelledCuspGeometry (FN.markedImage ρ) n)
    (h : ∀ j, C.peripheral.generator j = (markedImagePeripheral ρ).generator j ∨
      C.peripheral.generator j = ((markedImagePeripheral ρ).generator j)⁻¹)
    (hPos : ∀ j, PositiveParabolicPSL (ρ.val.hom (P.generator j))) :
    C.peripheral = markedImagePeripheral ρ := by
  have hGen (j : Fin n) : C.peripheral.generator j = (markedImagePeripheral ρ).generator j := by
    rcases h j with he | hi
    · exact he
    · have hA : PositiveParabolicPSL (C.peripheral.generator j : PSL2) := by
        rw [C.generator_eq,← C.lift.projects]
        exact positiveParabolicPSL_of_unit_frame _ _
          (WP.V5.Stage1.CuspFourier.atlas_generator_signed_frame C.lift.group C.atlas (C.labels j))
      rw [hi,Subgroup.coe_inv] at hA
      exact (positive_parabolic_inverse_exclusion (hPos j) hA).elim
  have hExt {Q T : PeripheralSystem (FN.markedImage ρ) n}
      (he : Q.generator = T.generator) : Q = T := by
    cases Q
    cases T
    cases he
    rfl
  exact hExt (funext hGen)

end WP.V5.GenuineChildCut
