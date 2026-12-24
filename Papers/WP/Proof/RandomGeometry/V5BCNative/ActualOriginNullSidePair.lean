import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRoofTriangleCover
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWidthOneNullFold

/-! A physical base side of a null face is exactly one of its consecutive
original width-one cusp fan sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.EuclideanConvexFan WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every positive original contact of the null plane is read in its true
finite real ideal coordinate. -/
theorem actual_origin_null_positive_contact_coordinate (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r : ℝ) (u : ℂ) (hPos : 0 < originKleinBoundaryWeight Γ P u) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    originKleinBoundaryWeight Γ P u = r * (1 - (v * star u).re) →
    ∃ x : ℝ, x ∈ actualOriginNullContactAbscissas Γ P Q r ∧ u = K (finiteKleinIdeal x) := by
  intro K v hU
  have hSite : ∃ a : Γ, originKleinPole (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))) = u := by
    by_contra! h
    exact hPos.ne' (originKleinBoundaryWeight_off_sites Γ P u h)
  obtain ⟨a,rfl⟩ := hSite
  let M := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
  let N := M * Q
  have h := (actual_origin_null_support_site_relation Γ P Q p hp hP r a).2.mp hU
  change 2 = (r * originKleinDecoration Q⁻¹) * (N 1 0)^2 at h
  have hN : N 1 0 ≠ 0 := by intro he; simp [he] at h
  let x := -(N 1 1 / N 1 0)
  have hPole := originKleinPole_precompose Q N
  rw [show N * Q⁻¹ = M from mul_inv_cancel_right M Q,originPole_eq_finiteKleinIdeal N hN] at hPole
  exact ⟨x,⟨a,hU,rfl⟩,hPole⟩

set_option maxHeartbeats 1900000 in
-- The original Klein action preserves the sign of the ideal chord determinant.
/-- If the original contact hull lies on one side of a chord through two
positive null-face contacts, that chord is an exact consecutive fan base. -/
theorem actual_origin_null_base_side_exact_consecutive (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r : ℝ) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let W := originKleinBoundaryWeight Γ P
    let X (q : ℂ) := r * (1 - (v * star q).re)
    let E := actualOriginNullContactAbscissas Γ P Q r
    (∀ w : ℂ, ‖w‖ = 1 → W w ≤ X w) →
    0 < W a → W a = X a → 0 < W b → W b = X b →
    (∀ w : ℂ, ‖w‖ = 1 → W w = X w → 0 ≤ orient a b w) →
    ∃ x y : ℝ, x ∈ E ∧ y ∈ E ∧ a = K (finiteKleinIdeal x) ∧ b = K (finiteKleinIdeal y) ∧
      x < y ∧ 0 < orient a b v ∧ ∀ z ∈ E, ¬(x < z ∧ z < y) := by
  intro K v W X E hMaj haP hXa hbP hXb hHalf
  let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hv : ‖v‖ = 1 := (kleinAction_norm_one_iff g (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hSelf : (v * star v).re = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hv,one_pow]
  have hXv : X v = 0 := by dsimp only [X]; rw [hSelf,sub_self,mul_zero]
  have hWv : W v = 0 :=
    ((hMaj v hv).trans_eq hXv).antisymm (originKleinBoundaryWeight_nonneg Γ P v)
  have hSideV : 0 < orient a b v := by
    apply lt_of_le_of_ne (hHalf v hv (hWv.trans hXv.symm))
    intro he
    rcases originKlein_ideal_point_on_line ha hb hv hab he.symm with h | h
    · exact haP.ne' (h ▸ hWv)
    · exact hbP.ne' (h ▸ hWv)
  obtain ⟨x,hx,hAX⟩ := actual_origin_null_positive_contact_coordinate Γ P Q p hp hP r a haP hXa
  obtain ⟨y,hy,hBY⟩ := actual_origin_null_positive_contact_coordinate Γ P Q p hp hP r b hbP hXb
  change a = K (finiteKleinIdeal x) at hAX
  change b = K (finiteKleinIdeal y) at hBY
  have hg : g.val.det = 1 := Q.det_coe
  have hXY := (kleinAction_orient_sign_closed g (finiteKleinIdeal x) (finiteKleinIdeal y)
    Complex.I (finiteKleinIdeal_norm x).le (finiteKleinIdeal_norm y).le (by simp)).1
  rw [hg,one_pow,one_mul] at hXY
  have hStd : 0 < orient (finiteKleinIdeal x) (finiteKleinIdeal y) Complex.I := by
    apply hXY.mp
    change 0 < orient (K (finiteKleinIdeal x)) (K (finiteKleinIdeal y)) v
    rwa [←hAX,←hBY]
  have hOrder : x < y := by
    rw [orient_finiteIdeal_pair_infty] at hStd
    have hDen : 0 < (1+x^2)*(1+y^2) := by positivity
    have hDiff := (lt_div_iff₀ hDen).mp hStd
    linarith
  refine ⟨x,y,hx,hy,hAX,hBY,hOrder,hSideV,?_⟩
  intro z hz hZ
  have hA := actual_origin_null_fan_site_contact Γ P Q p hp hP r z hz
  have hNonneg : 0 ≤ orient a b (K (finiteKleinIdeal z)) := hHalf _ hA.1 hA.2.1
  have hSZ : orient (finiteKleinIdeal x) (finiteKleinIdeal y) (finiteKleinIdeal z) < 0 := by
    rw [orient_finiteIdeal_pair]
    have hDen : 0 < (1+x^2)*(1+y^2)*(1+z^2) := by positivity
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (mul_pos (by norm_num)
        (sub_pos.mpr hOrder)) (sub_pos.mpr hZ.1)) (sub_neg.mpr hZ.2)) hDen
  have hS := (kleinAction_orient_sign_closed g (finiteKleinIdeal x) (finiteKleinIdeal y)
    (finiteKleinIdeal z) (finiteKleinIdeal_norm x).le (finiteKleinIdeal_norm y).le
      (finiteKleinIdeal_norm z).le).2
  rw [hg,one_pow,one_mul] at hS
  have hFinal :
      orient (K (finiteKleinIdeal x)) (K (finiteKleinIdeal y)) (K (finiteKleinIdeal z)) < 0 :=
    hS.mpr hSZ
  rw [←hAX,←hBY] at hFinal
  exact hFinal.not_ge hNonneg

/-- In the single-orbit case the true null base runs across one primitive
period, and the cusp generator mates the two actual radial sides. -/
theorem actual_origin_null_base_side_exact_width_one (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let W := originKleinBoundaryWeight Γ P
    let X (q : ℂ) := r * (1 - (v * star q).re)
    let E := actualOriginNullContactAbscissas Γ P Q r
    (∀ w : ℂ, ‖w‖ = 1 → W w ≤ X w) →
    0 < W a → W a = X a → 0 < W b → W b = X b →
    (∀ w : ℂ, ‖w‖ = 1 → W w = X w → 0 ≤ orient a b w) →
    (∀ x ∈ E, ∀ y ∈ E, ∃ n : ℤ, y = x + (n : ℝ)) →
    ∃ x : ℝ, x ∈ E ∧ x + 1 ∈ E ∧ a = K (finiteKleinIdeal x) ∧
      b = K (finiteKleinIdeal (x+1)) ∧ 0 < orient a b v ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f : SL(2, ℝ))) a = b ∧
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f : SL(2, ℝ))) v = v := by
  intro K v W X E hMaj haP hA hbP hB hHalf hO
  obtain ⟨x,y,hx,hy,hEX,hEY,hXY,hSide,hAdjacent⟩ :=
    actual_origin_null_base_side_exact_consecutive Γ P Q p hp hP r a b ha hb hab
      hMaj haP hA hbP hB hHalf
  obtain ⟨n,hn⟩ := hO x hx y hy
  have hNP : (0 : ℝ) < (n : ℝ) := by linarith only [hn,hXY]
  have hOne : (1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ n by have := Int.cast_pos.mp hNP; omega)
  have hR : x + 1 ∈ E := by
    simpa only [Int.cast_one] using
      actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r x hx 1
  have hWidth : y = x + 1 := by
    apply le_antisymm _ (by linarith only [hn,hOne])
    exact le_of_not_gt fun h => hAdjacent (x+1) hR ⟨lt_add_one _,h⟩
  rw [hWidth] at hEY
  refine ⟨x,hx,hR,hEX,hEY,hSide,?_,?_⟩
  · rw [hEX,hEY]
    exact actual_retained_primitive_translates_ideal_width_one Q f hQ x
  · exact WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed Q f 1 hQ

end WP.V5.Brownian.BC
