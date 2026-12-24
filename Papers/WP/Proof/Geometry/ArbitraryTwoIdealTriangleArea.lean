import Papers.WP.Proof.Geometry.IdealFrameOrientation
import Papers.WP.Proof.Geometry.SLTwoIdealTriangleTransport

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set Metric MeasureTheory InnerProductGeometry
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The genuine two-ideal/one-finite triangle in the original upper half-plane,
defined by the original Klein preimage of its actual Euclidean three-point hull. -/
def twoIdealFiniteTriangle (u v : ℂ) (q : ℍ) : Set ℍ :=
  klein ⁻¹' convexHull ℝ {u, v, klein q}

theorem twoIdeal_hull_eq_frame_hull (S : SL(2, ℝ)) (p q : ℍ) (u v : ℂ)
    (hq : S • p = q)
    (he : (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = u ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = v) ∨
          (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = v ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = u)) :
    slTwoIdealKleinFan S p = convexHull ℝ {u, v, klein q} := by
  rcases he with he | he
  · simp only [slTwoIdealKleinFan, he.1, he.2, hq]
  · simp only [slTwoIdealKleinFan, he.1, he.2, hq]
    rw [Set.insert_comm v u]

/-- The desired region identity is proved from the actual SL frame and its actual
endpoint formulas; it is never supplied as a geometric interface input. -/
theorem exists_twoIdealFiniteTriangle_frame (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (q : ℍ) (hnd : orient u v (klein q) ≠ 0) :
    ∃ S : SL(2, ℝ), ∃ p : ℍ, 0 < p.re ∧ S • p = q ∧
      ((kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = u ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = v) ∨
       (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = v ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = u)) ∧
      twoIdealFiniteTriangle u v q = slClosedTwoIdealTriangle S p := by
  obtain ⟨S, p, hp, hq, he⟩ := exists_ideal_frame_positive u v hu hv q hnd
  refine ⟨S, p, hp, hq, he, ?_⟩
  rw [slClosedTwoIdealTriangle_eq_klein_preimage S p hp,
    twoIdeal_hull_eq_frame_hull S p q u v hq he]
  rfl

theorem exists_twoIdealFiniteTriangle_angle_area (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (q : ℍ) (hnd : orient u v (klein q) ≠ 0) :
    ∃ S : SL(2, ℝ), ∃ p : ℍ, 0 < p.re ∧ S • p = q ∧
      ((kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = u ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = v) ∨
       (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = v ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = u)) ∧
      twoIdealFiniteTriangle u v q = slClosedTwoIdealTriangle S p ∧
      slTwoIdealCurve S (zeroInfinityVerticalCurve p) 0 = (q : ℂ) ∧
      slTwoIdealCurve S (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p))
        (zeroInfinityAngle p) = (q : ℂ) ∧
      slTwoIdealInteriorAngle S p ∈ Ioo 0 Real.pi ∧
      volume (twoIdealFiniteTriangle u v q) =
        ENNReal.ofReal (Real.pi - slTwoIdealInteriorAngle S p) := by
  obtain ⟨S, p, hp, hq, he, hregion⟩ := exists_twoIdealFiniteTriangle_frame u v hu hv q hnd
  have hcurves := slTwoIdeal_boundary_curve_vertices S p hp
  rw [hq] at hcurves
  refine ⟨S, p, hp, hq, he, hregion, hcurves.1, hcurves.2,
    slTwoIdealInteriorAngle_mem S p hp, ?_⟩
  rw [hregion]
  exact volume_slClosedTwoIdealTriangle S p hp

/-- The same area equality with the angle displayed directly at the original q,
using actual transported derivatives and the original Poincare metric scaling there. -/
theorem exists_twoIdealFiniteTriangle_derivative_area (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (q : ℍ) (hnd : orient u v (klein q) ≠ 0) :
    ∃ S : SL(2, ℝ), ∃ p : ℍ, 0 < p.re ∧ S • p = q ∧
      twoIdealFiniteTriangle u v q = slClosedTwoIdealTriangle S p ∧
      volume (twoIdealFiniteTriangle u v q) = ENNReal.ofReal (Real.pi -
        angle ((1 / q.im) • deriv (slTwoIdealCurve S (zeroInfinityVerticalCurve p)) 0)
          ((1 / q.im) • deriv (slTwoIdealCurve S
            (circleCurve (zeroInfinityRadius p) (zeroInfinityRadius p)))
              (zeroInfinityAngle p))) := by
  obtain ⟨S, p, hp, hq, _, hregion, _, _, _, harea⟩ :=
    exists_twoIdealFiniteTriangle_angle_area u v hu hv q hnd
  refine ⟨S, p, hp, hq, hregion, ?_⟩
  simpa only [slTwoIdealInteriorAngle, hq] using harea

end WP.Geometry.HyperbolicGaussBonnet
