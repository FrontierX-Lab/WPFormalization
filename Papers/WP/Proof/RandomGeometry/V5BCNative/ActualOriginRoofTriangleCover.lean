import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginUnitNullSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalPositiveFan
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOppositeContact

/-! Every finite point in the actual cofinite Klein disk belongs to an
original nondegenerate affine roof triangle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Actual positive contacts in the original retained frame have precisely
the indicated original site poles and weights. -/
theorem actual_origin_null_fan_site_contact (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r x : ℝ) (hx : x ∈ actualOriginNullContactAbscissas Γ P Q r) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let u := K (finiteKleinIdeal x)
    ‖u‖ = 1 ∧ originKleinBoundaryWeight Γ P u = r * (1 - (v * star u).re) ∧
      0 < originKleinBoundaryWeight Γ P u := by
  intro K v u
  obtain ⟨a,ha,hx⟩ := hx
  let M := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let N := M * Q
  have hR := (actual_origin_null_support_site_relation Γ P Q p hp hP r a).2.mp ha
  change 2 = (r * originKleinDecoration Q⁻¹) * (N 1 0)^2 at hR
  have hN : N 1 0 ≠ 0 := by intro he; simp [he] at hR
  have hPole := originKleinPole_precompose Q N
  rw [show N * Q⁻¹ = M from mul_inv_cancel_right M Q,originPole_eq_finiteKleinIdeal N hN] at hPole
  change x = -(N 1 1 / N 1 0) at hx
  rw [←hx] at hPole
  change originKleinPole M = u at hPole
  rw [←hPole]
  exact ⟨originKleinPole_norm M,ha,by
    rw [show originKleinBoundaryWeight Γ P (originKleinPole M) = originKleinDecoration M from
      originKleinBoundaryWeight_at_site Γ P p hp hP a]
    exact originKleinDecoration_pos _⟩

set_option maxHeartbeats 2300000 in
-- The literal affine support and the actual signed cusp frames are carried through both face types.
/-- The exact original roof is covered by nondegenerate physical ideal
triangles. On a two-site positive contact segment the two actual adjacent
planes supply a genuine triangle containing the same point. -/
theorem actual_cofinite_origin_roof_triangle_cover
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let W := originKleinBoundaryWeight Γ P
    ∃ (x y z : ℝ) (a b c : ℂ),
      let X (u : ℂ) := x + y * u.re + z * u.im
      let C := {u | ‖u‖ = 1 ∧ W u = X u}
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧
      a ∈ C ∧ b ∈ C ∧ c ∈ C ∧ 0 < orient a b c ∧
      q ∈ convexHull ℝ ({a,b,c} : Set ℂ) ∧
      X q = sInf (originKleinBoundaryMajorantValues W q) := by
  intro W
  obtain ⟨x,y,z,hX,hx,hRoof,hHull,hType⟩ :=
    actual_cofinite_origin_unit_envelope_face_cover Γ hf P p hp hP q hq
  let X (u : ℂ) := x + y * u.re + z * u.im
  let C := {u | ‖u‖ = 1 ∧ W u = X u}
  rcases hType with ⟨u,h,hh,hPlane,hFinite⟩ | ⟨f,Q,hfPrim,hQ,hVzero,hPlane⟩
  · have hNe : C.Nonempty := convexHull_nonempty_iff.mp ⟨q,hHull⟩
    obtain ⟨v,hv⟩ := hNe
    obtain ⟨Q,hQ⟩ := actual_klein_ideal_frame_exists v hv.1
    have hFan := actual_origin_positive_contact_polygon_fan C hFinite
      (fun _ h => h.1) Q (hQ.symm ▸ hv) q hq hHull
    rcases hFan with ⟨a,ha,haV,hPair,hSegment⟩ | ⟨a,b,_,ha,hb,hSign,hTri,_⟩
    · rw [hQ] at haV hPair hSegment
      have hPos (w : ℂ) (hw : w ∈ C) : 0 < W w := by
        rw [show W w = X w from hw.2]
        change 0 < (fun r : ℂ => x + y * r.re + z * r.im) w
        rw [hPlane]
        exact originKleinSupportPlane_pos u hh w hw.1.le
      have hStrict (w : ℂ) (hw : ‖w‖ = 1) (hSign : orient a v w < 0) : W w < X w := by
        apply lt_of_le_of_ne (hX w hw)
        intro h
        have hwC : w ∈ C := ⟨hw,h⟩
        rw [hPair] at hwC
        rcases hwC with rfl | rfl
        · rw [orient_self_left] at hSign
          exact (lt_irrefl _ hSign)
        · rw [orient_self_right] at hSign
          exact (lt_irrefl _ hSign)
      obtain ⟨x',y',z',b,hY,hb,hSign,_,hInter,_⟩ :=
        actual_origin_physical_positive_site_side_paired Γ P p hp hP a v ha.1 hv.1 haV
          x y z hX (hPos a ha) ha.2 (hPos v hv) hv.2 hStrict
      let Y (w : ℂ) := x' + y' * w.re + z' * w.im
      let D := {w | ‖w‖ = 1 ∧ W w = Y w}
      have hAD : a ∈ D := by
        have he : a ∈ segment ℝ a v := left_mem_segment _ _ _
        rw [←hInter] at he
        have hRoofY := actual_origin_boundary_majorant_eq_envelope_on_contact_hull W x' y' z' hY
          a he.2
        have hRoofA := actual_origin_boundary_majorant_eq_envelope_on_contact_hull W x y z hX
          a (subset_convexHull _ _ ha)
        exact ⟨ha.1,ha.2.trans (hRoofA.trans hRoofY.symm)⟩
      have hVD : v ∈ D := by
        have he : v ∈ segment ℝ a v := right_mem_segment _ _ _
        rw [←hInter] at he
        have hRoofY := actual_origin_boundary_majorant_eq_envelope_on_contact_hull W x' y' z' hY
          v he.2
        have hRoofV := actual_origin_boundary_majorant_eq_envelope_on_contact_hull W x y z hX
          v (subset_convexHull _ _ hv)
        exact ⟨hv.1,hv.2.trans (hRoofV.trans hRoofY.symm)⟩
      have hSide : 0 < orient v a b := by rw [orient_reverse]; exact neg_pos.mpr hSign
      have hTri : q ∈ convexHull ℝ ({v,a,b} : Set ℂ) :=
        (convexHull_mono (show ({a,v} : Set ℂ) ⊆ {v,a,b} from by
          rintro w (rfl | rfl) <;> simp)) hSegment
      have hqd : q ∈ convexHull ℝ D :=
        (convexHull_mono (show ({v,a,b} : Set ℂ) ⊆ D from by
          rintro w (rfl | rfl | rfl)
          · exact hVD
          · exact hAD
          · exact hb)) hTri
      exact ⟨x',y',z',v,a,b,hY,hVD,hAD,hb,hSide,hTri,
        actual_origin_boundary_majorant_eq_envelope_on_contact_hull W x' y' z' hY q hqd⟩
    · rw [hQ] at hSign hTri
      exact ⟨x,y,z,_,_,v,hX,ha,hb,hv,hSign,hTri,hRoof⟩
  · let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
    let K := kleinAction g
    let v := K Complex.I
    have hHull' : q ∈ convexHull ℝ {u | ‖u‖ = 1 ∧ W u = x * (1 - (v * star u).re)} := by
      change q ∈ convexHull ℝ {u | ‖u‖ = 1 ∧ W u = X u} at hHull
      have he : X = fun u => x * (1 - (v * star u).re) := hPlane
      rwa [he] at hHull
    obtain ⟨a,b,ha,hb,hab,_,hTri⟩ :=
      actual_origin_null_contact_hull_fan_cover Γ P Q p f hp hP hQ x hx q hq hHull'
    have hA := actual_origin_null_fan_site_contact Γ P Q p hp hP x a ha
    have hB := actual_origin_null_fan_site_contact Γ P Q p hp hP x b hb
    have hv : ‖v‖ = 1 := (kleinAction_norm_one_iff g (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
    have hvSelf : (v * star v).re = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hv,one_pow]
    have hXv : X v = 0 := by
      change (fun u : ℂ => x + y * u.re + z * u.im) v = 0
      rw [hPlane]
      change x * (1 - (v * star v).re) = 0
      rw [hvSelf,sub_self,mul_zero]
    have hgD : g.val.det = 1 := Q.det_coe
    have hSign := (kleinAction_orient_sign_closed g (finiteKleinIdeal a) (finiteKleinIdeal b)
      Complex.I (finiteKleinIdeal_norm a).le (finiteKleinIdeal_norm b).le (by simp)).1
    rw [hgD,one_pow,one_mul] at hSign
    have hPos : 0 < orient (finiteKleinIdeal a) (finiteKleinIdeal b) Complex.I := by
      rw [orient_finiteIdeal_pair_infty]
      exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
    have hAC : K (finiteKleinIdeal a) ∈ C := by
      have he : X (K (finiteKleinIdeal a)) = x * (1 - (v * star (K (finiteKleinIdeal a))).re) :=
        congrFun hPlane _
      exact ⟨hA.1,hA.2.1.trans he.symm⟩
    have hBC : K (finiteKleinIdeal b) ∈ C := by
      have he : X (K (finiteKleinIdeal b)) = x * (1 - (v * star (K (finiteKleinIdeal b))).re) :=
        congrFun hPlane _
      exact ⟨hB.1,hB.2.1.trans he.symm⟩
    exact ⟨x,y,z,_,_,v,hX,hAC,hBC,⟨hv,hVzero.trans hXv.symm⟩,hSign.mpr hPos,hTri,hRoof⟩

end WP.V5.Brownian.BC
