import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.RealNormalization
import Vendor.SurfaceClassification.PolygonCellRadial

/-! Extend the actual three-point real calibration through the true one-point
compactification, then radially through the original complex plane. -/

noncomputable section
open Set Topology
open scoped OnePoint

namespace WP.V5.Local.ConformalWitness.RoseCrossing

open WP.V5.Local.ConformalWitness.RibbonOrder

/-- The ORIGINAL punctured-circle coordinate chart supplies a genuine
one-point compactification; no new circle-map existence result is assumed. -/
def completedCircleChart (p : Circle) : OnePoint ℝ ≃ₜ Circle :=
  OnePoint.equivOfIsEmbeddingOfRangeEq p
    (fun t : ℝ => ((poleCoordinateHomeomorph p).symm t).val)
    (IsEmbedding.subtypeVal.comp (poleCoordinateHomeomorph p).symm.isEmbedding)
    (by
      ext z
      constructor
      · rintro ⟨t, rfl⟩
        exact ((poleCoordinateHomeomorph p).symm t).property
      · intro hz
        exact ⟨poleCoordinateHomeomorph p ⟨z, hz⟩,
          congrArg Subtype.val ((poleCoordinateHomeomorph p).symm_apply_apply ⟨z, hz⟩)⟩)

@[simp] theorem completedCircleChart_infty (p : Circle) : completedCircleChart p ∞ = p := rfl

@[simp] theorem completedCircleChart_coe (p : Circle) (t : ℝ) :
    completedCircleChart p (t : OnePoint ℝ) = ((poleCoordinateHomeomorph p).symm t).val := rfl

@[simp] theorem completedCircleChart_symm_pole (p : Circle) :
    (completedCircleChart p).symm p = ∞ := by
  apply (completedCircleChart p).injective
  rw [Homeomorph.apply_symm_apply, completedCircleChart_infty]

@[simp] theorem completedCircleChart_symm_point (p : Circle) (z : PuncturedAt p) :
    (completedCircleChart p).symm z.val = (poleCoordinateHomeomorph p z : OnePoint ℝ) := by
  apply (completedCircleChart p).injective
  rw [Homeomorph.apply_symm_apply, completedCircleChart_coe]
  exact congrArg Subtype.val ((poleCoordinateHomeomorph p).symm_apply_apply z).symm

theorem completedCircleChart_one_coe (t : ℝ) :
    completedCircleChart 1 (t : OnePoint ℝ) = circlePoint t := by
  change (1 : Circle)⁻¹⁻¹ * circlePoint t = circlePoint t
  simp only [inv_one, one_mul]

/-- The pole goes to1 and the three ACTUAL ordered finite coordinates go to
-ι,-1,+ι. The map is an explicit composition of genuine homeomorphisms. -/
def calibrateCircle (p : Circle) (a b c : PuncturedAt p)
    (hab : poleCoordinateHomeomorph p a < poleCoordinateHomeomorph p b)
    (hbc : poleCoordinateHomeomorph p b < poleCoordinateHomeomorph p c) : Circle ≃ₜ Circle :=
  (completedCircleChart p).symm.trans
    ((threePointOrderIso (poleCoordinateHomeomorph p a) (poleCoordinateHomeomorph p b)
      (poleCoordinateHomeomorph p c) hab hbc).toHomeomorph.onePointCongr |>.trans
        (completedCircleChart 1))

@[simp] theorem calibrateCircle_pole (p : Circle) (a b c : PuncturedAt p)
    (hab : poleCoordinateHomeomorph p a < poleCoordinateHomeomorph p b)
    (hbc : poleCoordinateHomeomorph p b < poleCoordinateHomeomorph p c) :
    calibrateCircle p a b c hab hbc p = 1 := by
  simp [calibrateCircle]

@[simp] theorem calibrateCircle_first (p : Circle) (a b c : PuncturedAt p)
    (hab : poleCoordinateHomeomorph p a < poleCoordinateHomeomorph p b)
    (hbc : poleCoordinateHomeomorph p b < poleCoordinateHomeomorph p c) :
    calibrateCircle p a b c hab hbc a.val = circlePoint (-1) := by
  simp only [calibrateCircle, Homeomorph.trans_apply, completedCircleChart_symm_point,
    Homeomorph.onePointCongr]
  change completedCircleChart 1 (threePointOrderIso _ _ _ hab hbc _ : OnePoint ℝ) = _
  rw [threePointOrderIso_first, completedCircleChart_one_coe]

@[simp] theorem calibrateCircle_middle (p : Circle) (a b c : PuncturedAt p)
    (hab : poleCoordinateHomeomorph p a < poleCoordinateHomeomorph p b)
    (hbc : poleCoordinateHomeomorph p b < poleCoordinateHomeomorph p c) :
    calibrateCircle p a b c hab hbc b.val = circlePoint 0 := by
  simp only [calibrateCircle, Homeomorph.trans_apply, completedCircleChart_symm_point,
    Homeomorph.onePointCongr]
  change completedCircleChart 1 (threePointOrderIso _ _ _ hab hbc _ : OnePoint ℝ) = _
  rw [threePointOrderIso_middle, completedCircleChart_one_coe]

@[simp] theorem calibrateCircle_last (p : Circle) (a b c : PuncturedAt p)
    (hab : poleCoordinateHomeomorph p a < poleCoordinateHomeomorph p b)
    (hbc : poleCoordinateHomeomorph p b < poleCoordinateHomeomorph p c) :
    calibrateCircle p a b c hab hbc c.val = circlePoint 1 := by
  simp only [calibrateCircle, Homeomorph.trans_apply, completedCircleChart_symm_point,
    Homeomorph.onePointCongr]
  change completedCircleChart 1 (threePointOrderIso _ _ _ hab hbc _ : OnePoint ℝ) = _
  rw [threePointOrderIso_last, completedCircleChart_one_coe]

open LeanEval.Topology.ClassificationOfSurfaces

/-- The genuine whole-plane extension uses stock proved radial-map inverses. -/
def radialPlaneHomeomorph (h : Circle ≃ₜ Circle) : ℂ ≃ₜ ℂ where
  toFun := Circle.radialMap h
  invFun := Circle.radialMap h.symm
  left_inv := Circle.radialMap_symm_apply h
  right_inv := Circle.radialMap_symm_apply h.symm
  continuous_toFun := Circle.continuous_radialMap h
  continuous_invFun := Circle.continuous_radialMap h.symm

@[simp] theorem radialPlaneHomeomorph_zero (h : Circle ≃ₜ Circle) :
    radialPlaneHomeomorph h 0 = 0 := Circle.radialMap_zero h

@[simp] theorem radialPlaneHomeomorph_norm (h : Circle ≃ₜ Circle) (z : ℂ) :
    ‖radialPlaneHomeomorph h z‖ = ‖z‖ := Circle.norm_radialMap h z

end WP.V5.Local.ConformalWitness.RoseCrossing
