import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPositiveOrbits
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDualConnectivity
import Papers.WP.Proof.Geometry.SemiIdealQuotientArea

/-! The physical triangles of the actual intrinsic roof have their exact
original Poincare area, with the same measurement after injective projection. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

/-- In an actual Klein triangle its interior consists of the three strict
geodesic side inequalities with the original orientation. -/
theorem ideal_triangle_interior_iff_chord_signs (a b c q : ℂ) (hPos : 0 < orient a b c) :
    q ∈ interior (convexHull ℝ ({a,b,c} : Set ℂ)) ↔
      0 < orient a b q ∧ 0 < orient b c q ∧ 0 < orient c a q := by
  have hBC : 0 < orient b c a := (orient_cyclic a b c) ▸ hPos
  have hCA : 0 < orient c a b := (orient_cyclic c a b).symm ▸ hPos
  have hSide (u v w : ℂ) (hOri : 0 < orient u v w)
      (hIn : q ∈ interior (convexHull ℝ ({u,v,w} : Set ℂ))) : 0 < orient u v q := by
    have hNe : u ≠ v := by
      intro he
      rw [he,show orient v v w = 0 by simp [orient]] at hOri
      exact lt_irrefl _ hOri
    have hSub : convexHull ℝ ({u,v,w} : Set ℂ) ⊆ {x | 0 ≤ orient u v x} := by
      apply convexHull_orient_nonneg
      rintro s (rfl | rfl | rfl)
      · rw [orient_self_left]
      · rw [orient_self_right]
      · exact hOri.le
    exact interior_orient_pos u v q hNe (interior_mono hSub hIn)
  constructor
  · intro hq
    have hBi : q ∈ interior (convexHull ℝ ({b,c,a} : Set ℂ)) := by
      convert hq using 3
      ext u
      simp [or_comm,or_left_comm]
    have hCi : q ∈ interior (convexHull ℝ ({c,a,b} : Set ℂ)) := by
      convert hBi using 3
      ext u
      simp [or_comm,or_left_comm]
    exact ⟨hSide a b c hPos hq,hSide b c a hBC hBi,hSide c a b hCA hCi⟩
  · rintro ⟨hAB,hBCq,hCAq⟩
    exact mem_interior_iff_mem_nhds.mpr
      (actual_ideal_triangle_mem_nhds_of_strict_sides a b c q hPos hAB hBCq hCAq)

set_option maxHeartbeats 1800000 in
-- The three literal chord formulas become two vertical inequalities and the physical semicircle inequality.
/-- In its original normalized cusp frame, a physical ideal triangle is
the exact open semicircular Poincare region. -/
theorem actual_origin_framed_ideal_triangle_interior (a b : ℝ) (hab : a < b) :
    {z : ℍ | klein z ∈ interior (convexHull ℝ
      ({finiteKleinIdeal a,finiteKleinIdeal b,Complex.I} : Set ℂ))} =
      semiIdealTriangle ((a + b) / 2) ((b-a) / 2) 0 Real.pi := by
  have hPos : 0 < orient (finiteKleinIdeal a) (finiteKleinIdeal b) Complex.I := by
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
  ext z
  rw [mem_ofPred_eq,ideal_triangle_interior_iff_chord_signs _ _ _ _ hPos,
    orient_finiteIdeal_chord_positive_y,orient_reverse Complex.I (finiteKleinIdeal b),
    orient_infty_finiteIdeal,orient_infty_finiteIdeal]
  have hD₁ : 0 < (1 + a^2) * kleinDenom z := mul_pos (by positivity) (kleinDenom_pos z)
  have hD₂ : 0 < (1 + b^2) * kleinDenom z := mul_pos (by positivity) (kleinDenom_pos z)
  have hD₃ : 0 < (1 + a^2) * (1 + b^2) * kleinDenom z :=
    mul_pos (by positivity) (kleinDenom_pos z)
  have hNumer : 0 < 4*(b-a) := mul_pos (by norm_num) (sub_pos.mpr hab)
  rw [div_pos_iff_of_pos_right hD₃,mul_pos_iff_of_pos_left hNumer,
    neg_pos,div_lt_iff₀ hD₂,zero_mul,div_pos_iff_of_pos_right hD₁]
  simp only [semiIdealTriangle,mem_ofPred_eq,Real.cos_pi,Real.cos_zero,mul_neg,mul_one]
  constructor
  · rintro ⟨hR,hB,hA⟩
    exact ⟨by linarith,by linarith,by nlinarith only [hR]⟩
  · rintro ⟨hA,hB,hR⟩
    exact ⟨by nlinarith only [hR],by linarith,by linarith⟩

set_option maxHeartbeats 1800000 in
-- Use exact signed determinant invariance in all three sides of the same actual triangle.
/-- The transported original Klein triangle is the physical Möbius image
of the normalized semicircle and vertical sides. -/
theorem actual_origin_moebius_ideal_triangle_interior (Q : SL(2, ℝ)) (a b : ℝ) (hab : a < b) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let T : Set ℍ := {z | klein z ∈
      interior (convexHull ℝ ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ))}
    T = (fun z : ℍ => Q • z) '' semiIdealTriangle ((a+b)/2) ((b-a)/2) 0 Real.pi := by
  intro K T
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let a' := finiteKleinIdeal a
  let b' := finiteKleinIdeal b
  let c' := Complex.I
  have ha : ‖a'‖ ≤ 1 := (finiteKleinIdeal_norm a).le
  have hb : ‖b'‖ ≤ 1 := (finiteKleinIdeal_norm b).le
  have hc : ‖c'‖ ≤ 1 := by simp [c']
  have hG : G.val.det = 1 := Q.det_coe
  have hOri (u v w : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
      0 < orient (K u) (K v) (K w) ↔ 0 < orient u v w := by
    have he := (kleinAction_orient_sign_closed G u v w hu hv hw).1
    rwa [hG,one_pow,one_mul] at he
  have hPos : 0 < orient a' b' c' := by
    change 0 < orient (finiteKleinIdeal a) (finiteKleinIdeal b) Complex.I
    rw [orient_finiteIdeal_pair_infty]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
  have hPos' : 0 < orient (K a') (K b') (K c') := (hOri a' b' c' ha hb hc).mpr hPos
  let U : Set ℍ := {z | klein z ∈ interior (convexHull ℝ ({a',b',c'} : Set ℂ))}
  have hImage : T = (fun z : ℍ => Q • z) '' U := by
    have hMove (z : ℍ) : Q • z ∈ T ↔ z ∈ U := by
      change klein (Q • z) ∈ interior (convexHull ℝ ({K a',K b',K c'} : Set ℂ)) ↔
        klein z ∈ interior (convexHull ℝ ({a',b',c'} : Set ℂ))
      have hZ : klein (Q • z) = K (klein z) := (kleinAction_klein G z).symm
      rw [hZ,ideal_triangle_interior_iff_chord_signs _ _ _ _ hPos',
        ideal_triangle_interior_iff_chord_signs _ _ _ _ hPos,
        hOri a' b' (klein z) ha hb (klein_norm_lt_one z).le,
        hOri b' c' (klein z) hb hc (klein_norm_lt_one z).le,
        hOri c' a' (klein z) hc ha (klein_norm_lt_one z).le]
    ext z
    constructor
    · intro hz
      exact ⟨Q⁻¹ • z,(hMove (Q⁻¹ • z)).mp (by rwa [smul_inv_smul]),smul_inv_smul _ _⟩
    · rintro ⟨w,hw,rfl⟩
      exact (hMove w).mpr hw
  have hU : U = semiIdealTriangle ((a+b)/2) ((b-a)/2) 0 Real.pi :=
    actual_origin_framed_ideal_triangle_interior a b hab
  rw [hImage,hU]

/-- The transported original Klein triangle has exactly area π in the
physical upper half-plane. -/
theorem actual_origin_framed_ideal_triangle_area (Q : SL(2, ℝ)) (a b : ℝ) (hab : a < b) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let T : Set ℍ := {z | klein z ∈
      interior (convexHull ℝ ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ))}
    volume T = ENNReal.ofReal Real.pi := by
  intro K T
  have hImage : T = (fun z : ℍ => Q • z) '' semiIdealTriangle ((a+b)/2) ((b-a)/2) 0 Real.pi :=
    actual_origin_moebius_ideal_triangle_interior Q a b hab
  rw [hImage]
  simpa only [sub_zero] using volume_moebius_semiIdealTriangle Q _ _ 0 Real.pi
    (half_pos (sub_pos.mpr hab)) le_rfl Real.pi_pos.le le_rfl

/-- Exact original quotient area of a physical roof triangle when its
interior projects injectively. -/
theorem actual_origin_projected_ideal_triangle_area (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (Q : SL(2, ℝ)) (a b : ℝ) (hab : a < b) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let T : Set ℍ := {z | klein z ∈
      interior (convexHull ℝ ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ))}
    InjOn (OrbitSurface.projection Γ) T →
    OrbitSurface.area Γ (OrbitSurface.projection Γ '' T) = ENNReal.ofReal Real.pi := by
  intro K T hInj
  have hT : IsOpen T := isOpen_interior.preimage continuous_klein
  rw [OrbitSurface.area_image Γ hT.measurableSet hInj]
  exact actual_origin_framed_ideal_triangle_area Q a b hab

end WP.V5.Brownian.BC
