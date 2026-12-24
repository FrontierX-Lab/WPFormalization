import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFaceIncidence

/-! The interior of each actual positive face projects injectively into
the same complete quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- The Klein affine support of a positive physical center determines that
actual center, independently of the reciprocal height parameter. -/
theorem actual_origin_positive_plane_center_unique (z w : ℍ) (h k : ℝ)
    (hh : 0 < h)
    (hEq : originKleinSupportPlane z h = originKleinSupportPlane w k) : z = w := by
  let A := originKleinSupportPlane z h 0
  have hA : 0 < A := originKleinSupportPlane_pos z hh 0 (by simp)
  have hz : (kleinDenom z/z.im)/h = A := by simp [originKleinSupportPlane,A]
  have hw : (kleinDenom w/w.im)/k = A := by
    simpa [originKleinSupportPlane,A] using (congrFun hEq (0 : ℂ)).symm
  have hL (q : ℂ) : A * (1 - (klein z * star q).re) = A * (1 - (klein w * star q).re) := by
    have he := congrFun hEq q
    simpa only [originKleinSupportPlane,mul_div_right_comm _ _ h,mul_div_right_comm _ _ k,hz,hw]
      using he
  apply klein_injective
  apply Complex.ext
  · have he := mul_left_cancel₀ hA.ne' (hL 1)
    simpa using he
  · have he := mul_left_cancel₀ hA.ne' (hL Complex.I)
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.I_re,Complex.I_im,mul_zero,mul_neg,mul_one,zero_sub,neg_neg] at he
    linarith only [he]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The full nearest polygon of an actual positive center is the
contact hull of the center's actual affine support plane. -/
theorem actual_origin_positive_face_affine_support (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (z : ℍ) :
    let W := originKleinBoundaryWeight Γ P
    ∃ h a b c : ℝ,
      let X (u : ℂ) := a + b*u.re + c*u.im
      0 < h ∧ X = originKleinSupportPlane z h ∧ (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧
        actualOriginPositiveFace Γ P z = convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} := by
  intro W
  let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  obtain ⟨g,hh,hMaj,hSite⟩ := actual_origin_boundary_support_at_every_point Γ P p hp hP z
  let h := 1 / (M g • z).im
  let a := (kleinDenom z/z.im) / h
  let b := -a * (klein z).re
  let c := -a * (klein z).im
  let X (u : ℂ) := a + b*u.re + c*u.im
  have hPlane : X = originKleinSupportPlane z h := by
    funext u
    simp only [X,originKleinSupportPlane,Complex.star_def,Complex.mul_re,Complex.conj_re,
      Complex.conj_im,a,b,c,div_eq_mul_inv]
    ring
  have hh₀ : 0 < h := hh
  have hM (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ originKleinSupportPlane z h u := hMaj u hu
  have hContact := actual_origin_positive_support_contacts_eq_nearest Γ P p hp hP z h hh₀
    hM ⟨originKleinPole (M g),originKleinPole_norm _,hSite⟩
  have hEq : actualOriginPositiveFace Γ P z = convexHull ℝ {u | ‖u‖ = 1 ∧ W u = X u} := by
    rw [hPlane,hContact,actualOriginPositiveFace]
    congr 1
    ext u
    constructor
    · rintro ⟨g,rfl,hg⟩
      exact ⟨g,rfl,hg⟩
    · rintro ⟨g,rfl,hg⟩
      exact ⟨g,rfl,hg⟩
  exact ⟨h,a,b,c,hh₀,hPlane,fun u hu => (hM u hu).trans_eq (congrFun hPlane u).symm,hEq⟩

set_option maxHeartbeats 1800000 in
-- The transported face and the original interior force equality of both actual positive centers.
/-- An original positive polygon has no nontrivial deck identification
inside its physical interior. -/
theorem actual_origin_positive_face_interior_projects_injectively (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (w : ℍ) :
    InjOn (OrbitSurface.projection Γ)
      {z : ℍ | klein z ∈ interior (actualOriginPositiveFace Γ P w)} := by
  intro z hz z' hz' hEq
  obtain ⟨g,hMove⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp hEq
  let A := (g : SL(2, ℝ))
  let G := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hK : kleinAction G (klein z) = klein z' := by
    rw [kleinAction_klein]
    exact congrArg klein hMove
  have hImg := actual_origin_positive_face_deck_transport Γ P g w
  have hIn : klein z' ∈ actualOriginPositiveFace Γ P (g • w) :=
    hImg ▸ ⟨klein z,interior_subset hz,hK⟩
  obtain ⟨h,a,b,c,hh,hA,hAMaj,hAFace⟩ := actual_origin_positive_face_affine_support Γ P p hp hP w
  obtain ⟨k,d,e,f,hk,hB,hBMaj,hBFace⟩ :=
    actual_origin_positive_face_affine_support Γ P p hp hP (g • w)
  have hAB : (fun u : ℂ => a + b*u.re + c*u.im) = (fun u : ℂ => d + e*u.re + f*u.im) := by
    by_contra h
    have hDis := actual_origin_distinct_support_face_interior_disjoint
      (originKleinBoundaryWeight Γ P) a b c d e f hAMaj hBMaj h
    have hI : klein z' ∈ interior (actualOriginPositiveFace Γ P w) := hz'
    rw [hAFace] at hI
    rw [hBFace] at hIn
    exact Set.disjoint_left.mp hDis hI hIn
  have hCentre : w = g • w :=
    actual_origin_positive_plane_center_unique w (g • w) h k hh (hA.symm.trans (hAB.trans hB))
  have he : g = 1 := IsCancelSMul.eq_one_of_smul hCentre.symm
  simpa only [he,one_smul] using hMove

end WP.V5.Brownian.BC
