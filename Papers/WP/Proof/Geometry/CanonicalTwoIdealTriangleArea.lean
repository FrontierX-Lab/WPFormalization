import Papers.WP.Proof.Geometry.CanonicalClosedDiskAngles

noncomputable section
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory InnerProductGeometry
open WP.Geometry.EuclideanConvexFan

namespace WP.Geometry.HyperbolicGaussBonnet

/-- The original triangle about one finite center and arbitrary closed-disk endpoints.
The definition contains neither a frame, an angle, nor any area assertion. -/
def canonicalClosedDiskTriangle (q : ℍ) (u v : ℂ) : Set ℍ :=
  klein ⁻¹' convexHull ℝ {klein q, u, v}

theorem canonicalClosedDiskTriangle_eq_twoIdeal (q : ℍ) (u v : ℂ) :
    canonicalClosedDiskTriangle q u v = twoIdealFiniteTriangle u v q := by
  have he : ({klein q, u, v} : Set ℂ) = {u, v, klein q} := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff]
    tauto
  exact congrArg (fun s : Set ℂ => klein ⁻¹' convexHull ℝ s) he

/-- Actual transported-curve angle identification on the original point and endpoints.
Both admissible endpoint orders give the same canonical unoriented finite angle. -/
theorem slTwoIdeal_angle_eq_original_canonical (S : SL(2, ℝ)) (p q : ℍ) (hp : 0 < p.re)
    (u v : ℂ) (hq : S • p = q)
    (he : (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = u ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = v) ∨
          (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = v ∧
            kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = u)) :
    slTwoIdealInteriorAngle S p = canonicalKleinAngle q u v := by
  rw [slTwoIdealInteriorAngle_eq_canonical S p hp, hq]
  rcases he with he | he
  · rw [he.1, he.2]
  · rw [he.1, he.2, canonicalKleinAngle_swap]

/-- No normalization-dependent angle is renamed: both actual curve angles are proved
identical to the same original derivative angle, hence independent of either real frame. -/
theorem slTwoIdeal_angle_frame_independent (u v : ℂ) (q : ℍ)
    (S T : SL(2, ℝ)) (p r : ℍ) (hp : 0 < p.re) (hr : 0 < r.re)
    (hS : S • p = q) (hT : T • r = q)
    (eS : (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = u ∧
             kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = v) ∨
           (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (-Complex.I) = v ∧
             kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I = u))
    (eT : (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (-Complex.I) = u ∧
             kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) Complex.I = v) ∨
           (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) (-Complex.I) = v ∧
             kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ T) Complex.I = u)) :
    slTwoIdealInteriorAngle S p = slTwoIdealInteriorAngle T r := by
  rw [slTwoIdeal_angle_eq_original_canonical S p q hp u v hS eS,
    slTwoIdeal_angle_eq_original_canonical T r q hr u v hT eT]

theorem canonical_twoIdeal_angle_mem (q : ℍ) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hnd : orient u v (klein q) ≠ 0) : canonicalKleinAngle q u v ∈ Ioo 0 Real.pi := by
  obtain ⟨S, p, hp, hq, he, _, _, _, hangle, _⟩ :=
    exists_twoIdealFiniteTriangle_angle_area u v hu hv q hnd
  rwa [slTwoIdeal_angle_eq_original_canonical S p q hp u v hq he] at hangle

/-- Actual original Poincare area of every nondegenerate two-ideal/one-finite triangle,
expressed using its frame-independent real inverse-Klein chord derivative angle. -/
theorem volume_canonical_twoIdealTriangle (q : ℍ) (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hnd : orient u v (klein q) ≠ 0) :
    volume (canonicalClosedDiskTriangle q u v) =
      ENNReal.ofReal (Real.pi - canonicalKleinAngle q u v) := by
  obtain ⟨S, p, hp, hq, he, _, _, _, _, harea⟩ :=
    exists_twoIdealFiniteTriangle_angle_area u v hu hv q hnd
  rw [canonicalClosedDiskTriangle_eq_twoIdeal,
    ← slTwoIdeal_angle_eq_original_canonical S p q hp u v hq he]
  exact harea

/-- Same formula in one actual finite/ideal vertex-angle convention: both genuine ideal
angles are zero, and the finite angle is the actual derivative angle at the original q. -/
theorem volume_canonical_twoIdealTriangle_angle_defect (q : ℍ) (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hnd : orient u v (klein q) ≠ 0) :
    volume (canonicalClosedDiskTriangle q u v) = ENNReal.ofReal
      (Real.pi - closedDiskVertexAngle (klein q) u v - closedDiskVertexAngle u v (klein q)
        - closedDiskVertexAngle v (klein q) u) := by
  rw [closedDiskVertexAngle_klein, closedDiskVertexAngle_ideal u _ _ hu,
    closedDiskVertexAngle_ideal v _ _ hv, sub_zero, sub_zero]
  exact volume_canonical_twoIdealTriangle q u v hu hv hnd

end WP.Geometry.HyperbolicGaussBonnet
