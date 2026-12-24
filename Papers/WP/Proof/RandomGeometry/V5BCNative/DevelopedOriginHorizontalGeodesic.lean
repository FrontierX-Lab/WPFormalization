import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginHorizontalDistance
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity

/-! The short genuine geodesic between two points of an original
horizontal segment stays in the same development. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.FiniteCut

private theorem klein_vertical_form_nonneg_iff (b : ℝ) (p : ℍ) :
    0 ≤ kleinVerticalForm b (klein p) ↔ b ≤ p.re := by
  have h := kleinVerticalForm_identity b p
  have hDen := kleinDenom_pos p
  constructor
  · intro hp
    have hMul := mul_nonneg hDen.le hp
    linarith only [h,hMul]
  · intro hp
    apply nonneg_of_mul_nonneg_left _ hDen
    rw [mul_comm,h]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hp)

private theorem klein_vertical_form_nonpos_iff (b : ℝ) (p : ℍ) :
    kleinVerticalForm b (klein p) ≤ 0 ↔ p.re ≤ b := by
  simpa only [not_lt] using not_congr (kleinVerticalForm_pos_iff b p)

private theorem horizontal_klein_chord_height_and_abscissa (p q z : ℍ)
    (hY : p.im = q.im) (hz : klein z ∈ segment ℝ (klein p) (klein q)) :
    z.re ∈ uIcc p.re q.re ∧ p.im ≤ z.im := by
  let l := min p.re q.re
  let u := max p.re q.re
  have h₀ := (klein_vertical_form_nonneg_iff l p).mpr (min_le_left p.re q.re)
  have h₁ := (klein_vertical_form_nonneg_iff l q).mpr (min_le_right p.re q.re)
  have h₂ := (klein_vertical_form_nonpos_iff u p).mpr (le_max_left p.re q.re)
  have h₃ := (klein_vertical_form_nonpos_iff u q).mpr (le_max_right p.re q.re)
  obtain ⟨a,b,ha,hb,hSum,hEq⟩ := hz
  have hL : l ≤ z.re := (klein_vertical_form_nonneg_iff l z).mp (by
    rw [←hEq,kleinVerticalForm_combo _ _ _ _ _ hSum]
    exact add_nonneg (mul_nonneg ha h₀) (mul_nonneg hb h₁))
  have hU : z.re ≤ u := (klein_vertical_form_nonpos_iff u z).mp (by
    rw [←hEq,kleinVerticalForm_combo _ _ _ _ _ hSum]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha h₂) (mul_nonpos_of_nonneg_of_nonpos hb h₃))
  have hX : z.re ∈ uIcc p.re q.re := ⟨hL,hU⟩
  let c := (p.re+q.re)/2
  let ρ := Real.sqrt ((p.re-c)^2+p.im^2)
  have hpCurve : (p.re-c)^2+p.im^2 = ρ^2 := (Real.sq_sqrt (by positivity)).symm
  have hSym : (q.re-c)^2 = (p.re-c)^2 := by dsimp only [c]; ring
  have hqCurve : (q.re-c)^2+q.im^2 = ρ^2 := by rw [hSym,←hY,hpCurve]
  have hzCurve : (z.re-c)^2+z.im^2 = ρ^2 := (kleinCircleForm_zero_iff c ρ z).mp (by
    rw [←hEq,kleinCircleForm_combo _ _ _ _ _ _ hSum,
      (kleinCircleForm_zero_iff c ρ p).mpr hpCurve,(kleinCircleForm_zero_iff c ρ q).mpr hqCurve]
    ring)
  have hSq : (z.re-c)^2 ≤ (p.re-c)^2 := by
    rcases le_total p.re q.re with h | h
    · rw [uIcc_of_le h] at hX
      dsimp only [c]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hX.1) (sub_nonneg.mpr hX.2)]
    · rw [uIcc_of_ge h] at hX
      dsimp only [c]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hX.1) (sub_nonneg.mpr hX.2)]
  refine ⟨hX, (sq_le_sq₀ p.im_pos.le z.im_pos.le).mp ?_⟩
  linarith only [hSq,hzCurve,hpCurve]

/-- Budd–Curien Proposition 37's horizontal distances are realized by
genuine geodesics of the original closed one-period development. -/
theorem finiteOrigin_horizontal_geodesic_in_actual_development
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (p q : ℍ) (hY : p.im = q.im) (hP : p.re ∈ Icc (0:ℝ) 1) (hQ : q.re ∈ Icc (0:ℝ) 1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let H := originRedHeight R.cusps.lift.group P
    (∀ x ∈ uIcc p.re q.re, H x ≤ p.im) →
      ∃ (γ : ℝ → ℍ) (a b : ℝ), Isometry γ ∧ γ a = p ∧ γ b = q ∧
        dist a b ≤ 2*Real.log (t.val.1.numLeaves:ℝ)+10 ∧
        ∀ x ∈ uIcc a b, (γ x).re ∈ Icc (0:ℝ) 1 ∧ H (γ x).re ≤ (γ x).im := by
  intro R P H hGraph
  obtain ⟨γ,hγ,⟨a,ha⟩,⟨b,hb⟩,_⟩ := kleinSegment_isometric_line p q
  refine ⟨γ,a,b,hγ,ha,hb,?_,?_⟩
  · rw [←hγ.dist_eq,ha,hb]
    exact finiteOrigin_horizontal_dist_le_paper_bound F t p q hY hP hQ hGraph
  · intro x hx
    have hb₀ : Wbtw ℝ a x b := mem_segment_iff_wbtw.mp (by rwa [segment_eq_uIcc])
    have hReal := dist_add_dist_eq_iff.mpr hb₀
    have hEq : dist p (γ x)+dist (γ x) q = dist p q := by
      rw [←ha,←hb,hγ.dist_eq,hγ.dist_eq,hγ.dist_eq]
      exact hReal
    have hChord := metric_between_mem_klein_segment p q (γ x) hEq
    obtain ⟨hX,hHeight⟩ := horizontal_klein_chord_height_and_abscissa p q (γ x) hY hChord
    exact ⟨ordConnected_Icc.uIcc_subset hP hQ hX,(hGraph _ hX).trans hHeight⟩

end WP.V5.Brownian.BC
