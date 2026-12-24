import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFaceIncidence

/-! Each actual consecutive null-fan triangle projects injectively in its
interior and contributes the original one ideal-triangle area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 2800000 in
-- A deck collision fixes the true null plane, hence its pole and actual cyclic stabilizer.
/-- A genuine consecutive original null fan triangle has no nontrivial
deck identification in its interior. -/
theorem actual_origin_null_fan_triangle_interior_projects_injectively
    (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ) (hf : f ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r a b : ℝ) (hr : 0 < r) (hab : a < b)
    (ha : a ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hb : b ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hAdjacent : ∀ u ∈ actualOriginNullContactAbscissas Γ P Q r, ¬(a < u ∧ u < b)) :
    let W := originKleinBoundaryWeight Γ P
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    InjOn (OrbitSurface.projection Γ)
      {z : ℍ | klein z ∈ interior (convexHull ℝ
        ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),v} : Set ℂ))} := by
  intro W K v hMaj z hz z' hz' hEq
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = r * (1 - (v * star u).re)}
  let S : Set ℂ := {K (finiteKleinIdeal a),K (finiteKleinIdeal b),v}
  obtain ⟨g,hMove⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp hEq
  let G := (g : SL(2, ℝ))
  let B := G * Q
  let K' := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let w := K' Complex.I
  let s := r * originKleinDecoration Q⁻¹ / originKleinDecoration B⁻¹
  let D := {u : ℂ | ‖u‖ = 1 ∧ W u = s * (1 - (w * star u).re)}
  let S' : Set ℂ := {K' (finiteKleinIdeal a),K' (finiteKleinIdeal b),w}
  obtain ⟨hs,hY,hFans⟩ := actual_origin_null_fan_deck_transport Γ P Q p g hp hP r hr hMaj
  have hSub : convexHull ℝ S ⊆ convexHull ℝ C :=
    actual_origin_null_contact_triangle_subset Γ P Q p hp hP r a b ha hb hMaj
  have hSub' : convexHull ℝ S' ⊆ convexHull ℝ D :=
    actual_origin_null_contact_triangle_subset Γ P B p hp hP s a b
      (hFans.symm ▸ ha) (hFans.symm ▸ hb) hY
  have hComp (u : ℂ) (hu : ‖u‖ ≤ 1) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) (K u) = K' u :=
    (slKleinAction_mul_closed _ _ (by simpa using hu)).symm
  have hSN : S ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ (rfl | rfl | rfl)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm a).le)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm b).le)
    · exact kleinAction_maps_closedDisk _ (by simp)
  have hImg : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) '' S = S' := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) ''
        ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ) = _
    rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
      hComp _ (finiteKleinIdeal_norm a).le,hComp _ (finiteKleinIdeal_norm b).le,hComp _ (by simp)]
  have hMap : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) (klein z) = klein z' := by
    rw [kleinAction_klein]
    exact congrArg klein hMove
  have hzD : klein z' ∈ convexHull ℝ D := by
    apply hSub'
    rw [←hImg,←kleinAction_image_convexHull_closed_exact _ _ hSN]
    exact ⟨klein z,interior_subset hz,hMap⟩
  have hCX : klein z' ∈ interior (convexHull ℝ C) := interior_mono hSub hz'
  let X (u : ℂ) := r + (-r*v.re)*u.re + (-r*v.im)*u.im
  let Y (u : ℂ) := s + (-s*w.re)*u.re + (-s*w.im)*u.im
  have hXform (u : ℂ) : X u = r * (1 - (v * star u).re) := by
    simp only [X,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hYform (u : ℂ) : Y u = s * (1 - (w * star u).re) := by
    simp only [Y,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hMajX (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ X u := (hMaj u hu).trans_eq (hXform u).symm
  have hMajY (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ Y u := (hY u hu).trans_eq (hYform u).symm
  have hPlane : X = Y := by
    by_contra h
    have hDis := actual_origin_distinct_support_face_interior_disjoint W r (-r*v.re) (-r*v.im)
      s (-s*w.re) (-s*w.im) hMajX hMajY h
    change Disjoint (interior (convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u}))
      (convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = Y u}) at hDis
    simp_rw [hXform,hYform] at hDis
    exact Set.disjoint_left.mp hDis hCX hzD
  have hv : ‖v‖ = 1 :=
    (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hw : ‖w‖ = 1 :=
    (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hSelf : (v * star v).re = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hv,one_pow]
  have he := congrFun hPlane v
  rw [hXform,hYform,hSelf,sub_self,mul_zero] at he
  have hwv : w = v :=
    (actual_null_ideal_eq_of_zero w v hw hv ((mul_eq_zero.mp he.symm).resolve_left hs.ne')).symm
  have hgFix : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) v = v :=
    (hComp Complex.I (by simp)).trans hwv
  obtain ⟨n,hn⟩ := cusp_boundary_fix_is_power Γ f hf Q 1 one_ne_zero hQ g hgFix
  have hWidth : b ≤ a + 1 := by
    apply le_of_not_gt
    intro h
    have hE : a + 1 ∈ actualOriginNullContactAbscissas Γ P Q r := by
      simpa only [Int.cast_one] using
        actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r a ha 1
    exact hAdjacent (a+1) hE ⟨lt_add_one _,h⟩
  let T : Set ℍ := {q | klein q ∈ interior (convexHull ℝ S)}
  have hT : T = (fun q : ℍ => Q • q) '' semiIdealTriangle ((a+b)/2) ((b-a)/2) 0 Real.pi :=
    actual_origin_moebius_ideal_triangle_interior Q a b hab
  have hStrip (q : ℍ) (hq : q ∈ T) :
      a < (Q⁻¹ • q).re ∧ (Q⁻¹ • q).re < b := by
    rw [hT] at hq
    obtain ⟨u,hu,rfl⟩ := hq
    rw [inv_smul_smul]
    simp only [semiIdealTriangle,mem_ofPred_eq,Real.cos_zero,Real.cos_pi,mul_neg,mul_one] at hu
    exact ⟨by linarith only [hu.1], by linarith only [hu.2.1]⟩
  have hzI := hStrip z hz
  have hzI' := hStrip z' hz'
  have hShift := framed_parabolic_zpow Q f 1 hQ n (Q⁻¹ • z)
  rw [mul_one,smul_inv_smul] at hShift
  have hZ : (Q⁻¹ • z').re = (n : ℝ) + (Q⁻¹ • z).re := by
    have h := hMove
    rw [hn] at h
    change (((f ^ n : Γ) : SL(2, ℝ)) • z) = z' at h
    rw [Subgroup.coe_zpow,hShift] at h
    have h' := congrArg (fun q : ℍ => (Q⁻¹ • q).re) h
    rw [inv_smul_smul,UpperHalfPlane.vadd_re] at h'
    exact h'.symm
  have hnL : (-1 : ℝ) < (n : ℝ) := by linarith only [hZ,hzI.2,hzI'.1,hWidth]
  have hnH : (n : ℝ) < (1 : ℝ) := by linarith only [hZ,hzI.1,hzI'.2,hWidth]
  have hnL' : (-1 : ℤ) < n := by exact_mod_cast hnL
  have hnH' : n < (1 : ℤ) := by exact_mod_cast hnH
  have hn0 : n = 0 := by omega
  simpa only [hn,hn0,zpow_zero,one_smul] using hMove

/-- Every actual consecutive null fan triangle contributes exactly one
original ideal triangle area in the same quotient. -/
theorem actual_origin_null_fan_triangle_quotient_area
    (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ) (hf : f ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r a b : ℝ) (hr : 0 < r) (hab : a < b)
    (ha : a ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hb : b ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hAdjacent : ∀ u ∈ actualOriginNullContactAbscissas Γ P Q r, ¬(a < u ∧ u < b)) :
    let W := originKleinBoundaryWeight Γ P
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let T : Set ℍ := {z | klein z ∈ interior (convexHull ℝ
      ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),v} : Set ℂ))}
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' T) = ENNReal.ofReal Real.pi := by
  intro W K v T hMaj
  exact actual_origin_projected_ideal_triangle_area Γ Q a b hab
    (actual_origin_null_fan_triangle_interior_projects_injectively Γ P Q p f hp hf hP hQ
      r a b hr hab ha hb hAdjacent hMaj)

end WP.V5.Brownian.BC
