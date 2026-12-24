import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRetainedNullMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullKleinFanGeometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinContactRoof
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldedSites

/-! The intrinsic origin roof contains a genuine null collar at each retained labelled cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

/-- Distinct actual labels have nonzero relative lower-left entries for every origin lift. -/
theorem actual_labelled_retained_relative_entry_ne_zero {Γ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Γ n) (i j : Fin n) (hij : i ≠ j) (a : S.lift.group) :
    let P := S.atlas.scaling (S.labels i)
    let Q := S.atlas.scaling (S.labels j)
    (P⁻¹ * ((a⁻¹ : S.lift.group) : SL(2, ℝ)) * Q) 1 0 ≠ 0 := by
  intro P Q h
  let M := P⁻¹ * ((a⁻¹ : S.lift.group) : SL(2, ℝ))
  let N := M * Q
  have hD : (N 1 1)^2 ≠ 0 := by
    change N 1 0 = 0 at h
    intro he
    have hPos := originKleinDecoration_pos N
    simp only [originKleinDecoration,h,he,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_add,div_zero,lt_irrefl] at hPos
  have hN : originKleinPole N = Complex.I := by
    change N 1 0 = 0 at h
    apply Complex.ext
    · simp [originKleinPole,h]
    · simp only [originKleinPole,h,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
        sub_zero,zero_add,Complex.I_im,div_self hD]
  have hp := originKleinPole_precompose Q N
  rw [show N * Q⁻¹ = M from mul_inv_cancel_right M Q,hN] at hp
  apply actual_labelled_cusp_klein_poles_ne S i j hij a 1
  change originKleinPole M = originKleinPole (Q⁻¹ * ((1⁻¹ : S.lift.group) : SL(2, ℝ)))
  rw [inv_one,Subgroup.coe_one,mul_one,originKleinPole_eq_actual_ideal_point Q⁻¹,inv_inv]
  exact hp

theorem orient_finiteIdeal_chord_positive_y (a b : ℝ) (z : ℍ) :
    orient (finiteKleinIdeal a) (finiteKleinIdeal b) (klein z) =
      (4 * (b - a) * (z.im^2 + (z.re-a)*(z.re-b))) /
        ((1 + a^2) * (1 + b^2) * kleinDenom z) := by
  simp only [finiteKleinIdeal,orient,cross,klein,kleinDenom,Complex.sub_re,Complex.sub_im]
  have hD : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  field_simp [show 1 + a ^ 2 ≠ 0 by positivity,show 1 + b ^ 2 ≠ 0 by positivity,hD]
  ring

private theorem finite_ideal_triangle_contains_high_bracket (a b : ℝ) (z : ℍ)
    (hab : a < b) (hWidth : b ≤ a + 1) (ha : a ≤ z.re) (hb : z.re ≤ b)
    (hy : 1 / 2 ≤ z.im) :
    klein z ∈ convexHull ℝ ({finiteKleinIdeal a,finiteKleinIdeal b,Complex.I} : Set ℂ) := by
  have hPos : 0 < orient (finiteKleinIdeal a) (finiteKleinIdeal b) Complex.I := by
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
  apply triangle_of_orient _ _ _ _ hPos
  · rw [orient_finiteIdeal_chord_positive_y]
    have hGap : (b-a)^2 ≤ (1 : ℝ)^2 :=
      (sq_le_sq₀ (sub_nonneg.mpr hab.le) zero_le_one).mpr (by linarith only [hWidth])
    have hYSq : (1 / 2 : ℝ)^2 ≤ z.im^2 :=
      (sq_le_sq₀ (by norm_num) z.im_pos.le).mpr hy
    have hSum : 0 ≤ z.im^2 + (z.re-a)*(z.re-b) := by
      nlinarith only [hYSq,hGap,sq_nonneg (z.re - (a+b)/2)]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab.le)) hSum)
      (mul_nonneg (by positivity) (kleinDenom_pos z).le)
  · rw [orient_reverse,orient_infty_finiteIdeal]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hb))
      (mul_nonneg (by positivity) (kleinDenom_pos z).le))
  · rw [orient_infty_finiteIdeal]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha))
      (mul_nonneg (by positivity) (kleinDenom_pos z).le)

set_option maxHeartbeats 2050000 in
-- Actual cusp periodicity guarantees a true triangle of width at most one at every abscissa.
/-- Every point at height at least one-half in an actual retained width-one frame is in
the null face for its actual positive-contact majorant. -/
theorem actual_origin_null_support_covers_retained_collar
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P Q : SL(2, ℝ)) (p f : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hr : 0 < r) (hNe : (actualOriginNullContactAbscissas Γ P Q r).Nonempty) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let W := originKleinBoundaryWeight Γ P
    let X (u : ℂ) := r * (1 - (v * star u).re)
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) →
    ∀ z : ℍ, 1 / 2 ≤ z.im → klein (Q • z) ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} := by
  intro K v W X hMaj z hy
  obtain ⟨a,b,ha,hb,hA,hB,hAdj⟩ :=
    actual_origin_null_contact_has_consecutive_pair Γ P Q p f hp hP hQ r hr z.re hNe
  have hWidth : b ≤ a + 1 := by
    apply le_of_not_gt
    intro h
    have hOne : a + 1 ∈ actualOriginNullContactAbscissas Γ P Q r := by
      simpa only [Int.cast_one] using
        actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r a ha 1
    exact hAdj (a + 1) hOne ⟨by linarith,h⟩
  let T : Set ℂ := {finiteKleinIdeal a,finiteKleinIdeal b,Complex.I}
  have hTri : klein z ∈ convexHull ℝ T :=
    finite_ideal_triangle_contains_high_bracket a b z (hA.trans_lt hB) hWidth hA hB.le hy
  let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let U := closedBall (0 : ℂ) 1
  have hTU : T ⊆ U := by
    rintro _ (rfl | rfl | rfl)
    · simp [U,mem_closedBall,finiteKleinIdeal_norm]
    · simp [U,mem_closedBall,finiteKleinIdeal_norm]
    · simp [U,mem_closedBall]
  have hTrans : K '' convexHull ℝ T ⊆ convexHull ℝ (K '' T) := by
    apply fractionalAffine_image_convexHull_subset (kleinActionNumer g) (kleinActionDenom g)
      (kleinActionNumer_combo g) (kleinActionDenom_combo g) U (convex_closedBall _ _) _ T hTU
    intro u hu
    exact kleinActionDenom_pos_closed g u (by simpa [U,mem_closedBall] using hu)
  have hImage : K '' T = {K (finiteKleinIdeal a),K (finiteKleinIdeal b),v} := by
    simp only [T,image_insert_eq,image_singleton]
    rfl
  have hz : klein (Q • z) ∈ convexHull ℝ (K '' T) := by
    apply hTrans
    refine ⟨klein z,hTri,?_⟩
    exact kleinAction_klein g z
  rw [hImage] at hz
  exact actual_origin_null_contact_triangle_subset Γ P Q p hp hP r a b ha hb hMaj hz

/-- The actual original labelled source has such a null collar at every retained label. -/
theorem actual_origin_labelled_retained_cusp_null_collar {Γ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Γ n) (i j : Fin n) (hij : i ≠ j) :
    let P := S.atlas.scaling (S.labels i)
    let Q := S.atlas.scaling (S.labels j)
    let W := originKleinBoundaryWeight S.lift.group P
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    ∃ r : ℝ,
      let X (u : ℂ) := r * (1 - (v * star u).re)
      0 < r ∧ (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧
      (actualOriginNullContactAbscissas S.lift.group P Q r).Nonempty ∧
      ∀ z : ℍ, 1 / 2 ≤ z.im → klein (Q • z) ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} := by
  intro P Q W v
  let Δ := S.lift.group
  let _ : DiscreteTopology Δ := S.discrete
  let _ : IsCancelSMul Δ ℍ := S.free
  let p := S.atlas.generator (S.labels i)
  let f := S.atlas.generator (S.labels j)
  have hp := atlas_generator_primitive Δ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Δ S.atlas (S.labels i)
  have hQ := atlas_generator_signed_frame Δ S.atlas (S.labels j)
  have hD := actual_labelled_retained_relative_entry_ne_zero S i j hij
  obtain ⟨r,hr,hMaj,hNe⟩ := actual_retained_cusp_origin_null_support_exists Δ P Q p f hp hP hQ hD
  exact ⟨r,hr,hMaj,hNe,actual_origin_null_support_covers_retained_collar Δ P Q p f hp hP hQ r hr
    hNe hMaj⟩

/-- In the actual width-one collar of every distinct retained label, one genuine null
coefficient gives the exact affine roof of the original boundary data. -/
theorem actual_origin_labelled_retained_cusp_null_roof {Γ : SurfaceGroup} {n : ℕ}
    (S : LabelledCuspGeometry Γ n) (i j : Fin n) (hij : i ≠ j) :
    let P := S.atlas.scaling (S.labels i)
    let Q := S.atlas.scaling (S.labels j)
    let W := originKleinBoundaryWeight S.lift.group P
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℍ, 1 / 2 ≤ z.im →
      let q := klein (Q • z)
      r * (1 - (v * star q).re) = sInf (originKleinBoundaryMajorantValues W q) := by
  intro P Q W v
  obtain ⟨r,hr,hMaj,_,hHull⟩ := actual_origin_labelled_retained_cusp_null_collar S i j hij
  have hAff (u : ℂ) : r * (1 - (v * star u).re) =
      r + (-r*v.re) * u.re + (-r*v.im) * u.im := by
    simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  refine ⟨r,hr,fun z hz => ?_⟩
  have hTri := hHull z hz
  change klein (Q • z) ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = r * (1 - (v * star u).re)} at hTri
  simp_rw [hAff] at hTri
  change r * (1 - (v * star (klein (Q • z))).re) =
    sInf (originKleinBoundaryMajorantValues W (klein (Q • z)))
  rw [hAff]
  exact actual_origin_boundary_majorant_eq_envelope_on_contact_hull W r (-r*v.re) (-r*v.im)
    (fun u hu => (hMaj u hu).trans_eq (hAff u)) _ hTri

end WP.V5.Brownian.BC
