import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPositiveFaceProjection
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullTriangleProjection

/-! Different actual contact-face orbits have disjoint interiors in the
original quotient. In particular, a consecutive null fan interior is
disjoint from all positive face interiors after projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A collision between interiors of original positive faces in the
actual quotient forces their centers to be deck translates. -/
theorem actual_origin_positive_face_interiors_project_overlap_only_same_orbit
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (w w' z z' : ℍ) (hz : klein z ∈ interior (actualOriginPositiveFace Γ P w))
    (hz' : klein z' ∈ interior (actualOriginPositiveFace Γ P w'))
    (he : OrbitSurface.projection Γ z = OrbitSurface.projection Γ z') :
    ∃ g : Γ, g • w = w' := by
  obtain ⟨g,hMove⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp he
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))
  have hK : kleinAction G (klein z) = klein z' := by
    rw [kleinAction_klein]
    exact congrArg klein hMove
  have hImage := actual_origin_positive_face_deck_transport Γ P g w
  have hIn : klein z' ∈ actualOriginPositiveFace Γ P (g • w) :=
    hImage ▸ ⟨klein z,interior_subset hz,hK⟩
  obtain ⟨h,a,b,c,hh,hA,hAMaj,hAFace⟩ :=
    actual_origin_positive_face_affine_support Γ P p hp hP w'
  obtain ⟨k,d,e,f,_,hB,hBMaj,hBFace⟩ :=
    actual_origin_positive_face_affine_support Γ P p hp hP (g • w)
  have hAB : (fun u : ℂ => a + b*u.re + c*u.im) = (fun u : ℂ => d + e*u.re + f*u.im) := by
    by_contra h
    have hDis := actual_origin_distinct_support_face_interior_disjoint
      (originKleinBoundaryWeight Γ P) a b c d e f hAMaj hBMaj h
    rw [hAFace] at hz'
    rw [hBFace] at hIn
    exact Set.disjoint_left.mp hDis hz' hIn
  refine ⟨g,?_⟩
  exact (actual_origin_positive_plane_center_unique w' (g • w) h k hh
    (hA.symm.trans (hAB.trans hB))).symm

/-- The images of interiors of two original positive faces with
centers in distinct deck orbits are disjoint in the actual quotient. -/
theorem actual_origin_positive_face_projected_interiors_disjoint
    (P : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (w w' : ℍ) (hDifferent : ∀ g : Γ, g • w ≠ w') :
    Disjoint
      (OrbitSurface.projection Γ '' {z : ℍ | klein z ∈ interior (actualOriginPositiveFace Γ P w)})
      (OrbitSurface.projection Γ ''
        {z : ℍ | klein z ∈ interior (actualOriginPositiveFace Γ P w')}) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
  obtain ⟨g,hg⟩ := actual_origin_positive_face_interiors_project_overlap_only_same_orbit
    Γ P p hp hP w w' z z' hz hz' he.symm
  exact hDifferent g hg

/-- An actual null fan triangle projects to a set disjoint from the
projected interior of every original positive face. -/
theorem actual_origin_positive_face_projected_interior_disjoint_null_triangle
    (P Q : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (w : ℍ) (r a b : ℝ) (hr : 0 < r)
    (ha : a ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hb : b ∈ actualOriginNullContactAbscissas Γ P Q r) :
    let W := originKleinBoundaryWeight Γ P
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    Disjoint
      (OrbitSurface.projection Γ '' {z : ℍ | klein z ∈ interior (actualOriginPositiveFace Γ P w)})
      (OrbitSurface.projection Γ '' {z : ℍ | klein z ∈ convexHull ℝ
        ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),v} : Set ℂ)}) := by
  intro W K v hMaj
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
  obtain ⟨g,hMove⟩ := (OrbitSurface.projection_eq_iff Γ z' z).mp he
  let G := (g : SL(2, ℝ))
  let B := G * Q
  let K' := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let v' := K' Complex.I
  let s := r * originKleinDecoration Q⁻¹ / originKleinDecoration B⁻¹
  let D := {u : ℂ | ‖u‖ = 1 ∧ W u = s * (1 - (v' * star u).re)}
  let T : Set ℂ := {K (finiteKleinIdeal a),K (finiteKleinIdeal b),v}
  let T' : Set ℂ := {K' (finiteKleinIdeal a),K' (finiteKleinIdeal b),v'}
  obtain ⟨hs,hY,hFans⟩ := actual_origin_null_fan_deck_transport Γ P Q p g hp hP r hr hMaj
  have hComp (u : ℂ) (hu : ‖u‖ ≤ 1) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) (K u) = K' u :=
    (slKleinAction_mul_closed _ _ (by simpa using hu)).symm
  have hTN : T ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ (rfl | rfl | rfl)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm a).le)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm b).le)
    · exact kleinAction_maps_closedDisk _ (by simp)
  have hT : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) '' T = T' := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) ''
      ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ) = _
    rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
      hComp _ (finiteKleinIdeal_norm a).le,hComp _ (finiteKleinIdeal_norm b).le,hComp _ (by simp)]
  have hMap : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) (klein z') = klein z := by
    rw [kleinAction_klein]
    exact congrArg klein hMove
  have hzT : klein z ∈ convexHull ℝ T' := by
    rw [←hT,←kleinAction_image_convexHull_closed_exact _ _ hTN]
    exact ⟨klein z',hz',hMap⟩
  have hSub : convexHull ℝ T' ⊆ convexHull ℝ D :=
    actual_origin_null_contact_triangle_subset Γ P B p hp hP s a b
      (hFans.symm ▸ ha) (hFans.symm ▸ hb) hY
  obtain ⟨h,c,d,e,hh,hA,hAMaj,hAFace⟩ :=
    actual_origin_positive_face_affine_support Γ P p hp hP w
  let X (u : ℂ) := c + d*u.re + e*u.im
  let Y (u : ℂ) := s + (-s*v'.re)*u.re + (-s*v'.im)*u.im
  have hYform (u : ℂ) : Y u = s * (1 - (v' * star u).re) := by
    simp only [Y,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hv : ‖v'‖ = 1 :=
    (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hSelf : (v' * star v').re = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hv,one_pow]
  have hXY : X ≠ Y := by
    intro he
    have hPos : 0 < originKleinSupportPlane w h v' :=
      originKleinSupportPlane_pos w hh v' (by simpa [mem_closedBall,dist_zero_right] using hv.le)
    have hEq := congrFun (hA.symm.trans he) v'
    rw [hYform,hSelf,sub_self,mul_zero] at hEq
    exact hPos.ne' hEq
  have hMajY (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ Y u :=
    (hY u hu).trans_eq (hYform u).symm
  have hDis := actual_origin_distinct_support_face_interior_disjoint
    W c d e s (-s*v'.re) (-s*v'.im) hAMaj hMajY hXY
  change Disjoint (interior (convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u}))
    (convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = Y u}) at hDis
  simp_rw [hYform] at hDis
  rw [hAFace] at hz
  exact Set.disjoint_left.mp hDis hz (hSub hzT)

end WP.V5.Brownian.BC
