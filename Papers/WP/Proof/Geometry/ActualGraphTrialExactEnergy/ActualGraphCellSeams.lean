import Papers.WP.Proof.Geometry.ActualStarHarmonicTrial.ActualStarTrialCellEnergy

/-! The two angular conventions differ only by a true null seam in the
original H2 volume. The actual Fermi homeomorphism transports this fact;
no closed period-cell injectivity is asserted. -/

noncomputable section
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Stage1.FermiCollar
open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCompactCore
open Axial Axial.Classification Axial.CyclicCoordinates

variable (Gamma : Subgroup SL(2, ℝ)) [IsCancelSMul Gamma ℍ]

theorem actual_primitive_Fermi_angular_seam_ae (c : Classes.Primitive Gamma) (s : Set ℝ) :
    ((actualPrimitiveFermiChart Gamma c).symm '' (s ×ˢ Ico (0 : ℝ) 1)) =ᵐ[volume]
      ((actualPrimitiveFermiChart Gamma c).symm '' (s ×ˢ Icc (0 : ℝ) 1)) := by
  let e := actualPrimitiveFermiChart Gamma c
  have hp : (s ×ˢ Ico (0 : ℝ) 1 : Set Plane) =ᵐ[volume]
      (s ×ˢ Icc (0 : ℝ) 1 : Set Plane) :=
    Measure.set_prod_ae_eq EventuallyEq.rfl Ico_ae_eq_Icc
  have hphys : (s ×ˢ Ico (0 : ℝ) 1 : Set Plane) =ᵐ[physicalFermiArea (Classes.length Gamma c)]
      (s ×ˢ Icc (0 : ℝ) 1 : Set Plane) :=
    (withDensity_absolutelyContinuous volume _).ae_eq hp
  have hmp := axialFermiChart_symm_measurePreserving (classDeck Gamma c)
    (classDeck_hyperbolic Gamma c)
  rw [original_class_deck_length] at hmp
  have hinv : MeasurePreserving e volume (physicalFermiArea (Classes.length Gamma c)) :=
    MeasurePreserving.symm e.symm.toMeasurableEquiv hmp
  have he (T : Set Plane) : e.symm '' T = e ⁻¹' T := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hp
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
  rw [he, he]
  exact hinv.quasiMeasurePreserving.preimage_ae_eq hphys

end WP.V5.Stage1.FermiCollar
