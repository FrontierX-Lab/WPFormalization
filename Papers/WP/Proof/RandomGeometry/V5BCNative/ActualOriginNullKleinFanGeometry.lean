import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullContactFan

/-! Each finite point on a true null face belongs to the ideal triangle of
its actual consecutive positive contacts and the original retained cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- The ideal Klein pole of a finite real point of the half-plane boundary. -/
def finiteKleinIdeal (x : ℝ) : ℂ :=
  ⟨2 * x / (1 + x ^ 2),(x ^ 2 - 1) / (1 + x ^ 2)⟩

/-- Finite real boundary coordinates lie on the ideal Klein circle. -/
theorem finiteKleinIdeal_norm (x : ℝ) : ‖finiteKleinIdeal x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp only [finiteKleinIdeal]
  field_simp [show 1 + x ^ 2 ≠ 0 by positivity]
  ring

/-- The original site pole has a finite real Klein coordinate when its lower-left entry
is nonzero. -/
theorem originPole_eq_finiteKleinIdeal (N : SL(2, ℝ)) (hN : N 1 0 ≠ 0) :
    originKleinPole N = finiteKleinIdeal (-(N 1 1 / N 1 0)) := by
  have hD : (N 1 0)^2 + (N 1 1)^2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hN) (sq_nonneg _)).ne'
  have hE : 1 + (-(N 1 1 / N 1 0))^2 ≠ 0 := by positivity
  apply Complex.ext
  · dsimp only [originKleinPole,finiteKleinIdeal]
    field_simp [hN,hD,hE]
  · dsimp only [originKleinPole,finiteKleinIdeal]
    field_simp [hN,hD,hE]

private theorem originPole_of_relative_finite (M Q : SL(2, ℝ))
    (hN : (M * Q) 1 0 ≠ 0) :
    originKleinPole M = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
      (finiteKleinIdeal (-((M * Q) 1 1 / (M * Q) 1 0))) := by
  have h := originKleinPole_precompose Q (M * Q)
  rwa [mul_inv_cancel_right M Q,originPole_eq_finiteKleinIdeal (M * Q) hN] at h

/-- The signed side of a chord through two finite real ideal coordinates. -/
theorem orient_finiteIdeal_pair (a b x : ℝ) :
    orient (finiteKleinIdeal a) (finiteKleinIdeal b) (finiteKleinIdeal x) =
      (4 * (b - a) * (x - a) * (x - b)) /
        ((1 + a ^ 2) * (1 + b ^ 2) * (1 + x ^ 2)) := by
  simp only [finiteKleinIdeal,orient,cross,Complex.sub_re,Complex.sub_im]
  field_simp [show 1 + a ^ 2 ≠ 0 by positivity,show 1 + b ^ 2 ≠ 0 by positivity,
    show 1 + x ^ 2 ≠ 0 by positivity]
  ring

/-- The ideal point at infinity lies on the positive side of an increasing real chord. -/
theorem orient_finiteIdeal_pair_infty (a b : ℝ) :
    orient (finiteKleinIdeal a) (finiteKleinIdeal b) Complex.I =
      4 * (b - a) / ((1 + a ^ 2) * (1 + b ^ 2)) := by
  simp only [finiteKleinIdeal,orient,cross,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
  field_simp [show 1 + a ^ 2 ≠ 0 by positivity,show 1 + b ^ 2 ≠ 0 by positivity]
  ring

/-- The genuine vertical geodesic side is the sign of the horizontal displacement. -/
theorem orient_infty_finiteIdeal (a : ℝ) (z : ℍ) :
    orient Complex.I (finiteKleinIdeal a) (klein z) =
      (4 * (z.re - a)) / ((1 + a ^ 2) * kleinDenom z) := by
  simp only [finiteKleinIdeal,orient,cross,klein,kleinDenom,Complex.sub_re,
    Complex.sub_im,Complex.I_re,Complex.I_im]
  have hD : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  field_simp [show 1 + a ^ 2 ≠ 0 by positivity,hD]
  ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 2250000 in
-- Convex hull and consecutive horizontal contact order give all three physical side signs.
/-- An actual null support hull is covered in the finite disk by
genuine fan triangles with consecutive positive contacts in the
original width-one retained cusp frame. -/
theorem actual_origin_null_contact_hull_fan_cover (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r : ℝ) (hr : 0 < r) (q : ℂ) (hq : ‖q‖ < 1) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
    let v := kleinAction g Complex.I
    let W := originKleinBoundaryWeight Γ P
    let X (u : ℂ) := r * (1 - (v * star u).re)
    let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
    let E := actualOriginNullContactAbscissas Γ P Q r
    q ∈ convexHull ℝ C →
    ∃ a b : ℝ, a ∈ E ∧ b ∈ E ∧ a < b ∧ (∀ x ∈ E, ¬(a < x ∧ x < b)) ∧
      q ∈ convexHull ℝ ({kleinAction g (finiteKleinIdeal a),
        kleinAction g (finiteKleinIdeal b),v} : Set ℂ) := by
  intro g v W X C E hHull
  have hNe : E.Nonempty :=
    actual_origin_null_contact_abscissas_nonempty_of_hull Γ P Q r hr q hq hHull
  let J := kleinAction g⁻¹
  have hBall : J q ∈ ball (0 : ℂ) 1 := kleinAction_mem_ball _ (by simpa using hq)
  let z := kleinHomeomorph.symm ⟨J q,hBall⟩
  have hz : klein z = J q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨J q,hBall⟩)
  have hRestore : kleinAction g (klein z) = q := by
    rw [hz]
    exact kleinAction_inv_closedDisk g⁻¹ (by simpa using hq.le)
  obtain ⟨a,b,ha,hb,haz,hzb,hAdj⟩ :=
    actual_origin_null_contact_has_consecutive_pair Γ P Q p f hp hP hQ r hr z.re hNe
  have hab : a < b := haz.trans_lt hzb
  let A := finiteKleinIdeal a
  let B := finiteKleinIdeal b
  let A' := kleinAction g A
  let B' := kleinAction g B
  have hA : ‖A‖ ≤ 1 := (finiteKleinIdeal_norm a).le
  have hB : ‖B‖ ≤ 1 := (finiteKleinIdeal_norm b).le
  have hSign (u w x : ℂ) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
      0 ≤ orient u w x → 0 ≤ orient (kleinAction g u) (kleinAction g w) (kleinAction g x) := by
    intro hn
    have h := (kleinAction_orient_sign_closed g u w x hu hw hx).2
    have hg : g.val.det = 1 := Q.det_coe
    rw [hg,one_pow,one_mul] at h
    exact le_of_not_gt fun hBad => hn.not_gt (h.mp hBad)
  have hPos : 0 < orient A B Complex.I := by
    rw [show orient A B Complex.I = _ from orient_finiteIdeal_pair_infty a b]
    exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)
  have hABC : 0 < orient A' B' v := by
    have h := (kleinAction_orient_sign_closed g A B Complex.I hA hB (by simp)).1
    have hg : g.val.det = 1 := Q.det_coe
    rw [hg,one_pow,one_mul] at h
    exact h.mpr hPos
  have hContactSide (u : ℂ) (hu : u ∈ C) : 0 ≤ orient A' B' u := by
    let M (e : Γ) := P⁻¹ * ((e⁻¹ : Γ) : SL(2, ℝ))
    by_cases hSite : ∃ e : Γ, originKleinPole (M e) = u
    · obtain ⟨e,rfl⟩ := hSite
      let N := M e * Q
      let x := -(N 1 1 / N 1 0)
      have hx : x ∈ E := ⟨e,hu.2,rfl⟩
      have hEq := (actual_origin_null_support_site_relation Γ P Q p hp hP r e).2.mp hu.2
      have hN : N 1 0 ≠ 0 := by
        intro he
        change 2 = (r * originKleinDecoration Q⁻¹) * (N 1 0)^2 at hEq
        simp [he] at hEq
      have hPole : originKleinPole (M e) = kleinAction g (finiteKleinIdeal x) :=
        originPole_of_relative_finite (M e) Q hN
      rw [hPole]
      apply hSign A B (finiteKleinIdeal x) hA hB (finiteKleinIdeal_norm x).le
      have hOutside : x ≤ a ∨ b ≤ x := not_and_or.mp (hAdj x hx) |>.imp
        le_of_not_gt le_of_not_gt
      rw [show orient A B (finiteKleinIdeal x) = _ from orient_finiteIdeal_pair a b x]
      apply div_nonneg _ (by positivity)
      have hp : 0 ≤ (x - a) * (x - b) := by
        rcases hOutside with hc | hc
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc)
            (sub_nonpos.mpr (hc.trans hab.le))
        · exact mul_nonneg (sub_nonneg.mpr (hab.le.trans hc)) (sub_nonneg.mpr hc)
      nlinarith only [mul_nonneg (sub_nonneg.mpr hab.le) hp]
    · have hU : W u = 0 := originKleinBoundaryWeight_off_sites Γ P u (fun e he => hSite ⟨e,he⟩)
      have hZ : 1 - (v * star u).re = 0 := by
        have hX : X u = 0 := hu.2.symm.trans hU
        exact (mul_eq_zero.mp hX).resolve_left hr.ne'
      have hv : ‖v‖ = 1 := (kleinAction_norm_one_iff g (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
      have he := actual_null_ideal_eq_of_zero v u hv hu.1 hZ
      rw [he]
      exact hABC.le
  have hABq : 0 ≤ orient A' B' q := convexHull_orient_nonneg A' B' C hContactSide q hHull
  have hzN : ‖klein z‖ ≤ 1 := (klein_norm_lt_one z).le
  have hDen : 0 ≤ kleinDenom z := by unfold kleinDenom; positivity
  have hBq : 0 ≤ orient B' v q := by
    rw [←hRestore]
    apply hSign B Complex.I (klein z) hB (by simp) hzN
    rw [orient_reverse,orient_infty_finiteIdeal]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hzb.le))
      (mul_nonneg (by positivity) hDen))
  have hAq : 0 ≤ orient v A' q := by
    rw [←hRestore]
    apply hSign Complex.I A (klein z) (by simp) hA hzN
    rw [orient_infty_finiteIdeal]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr haz))
      (mul_nonneg (by positivity) hDen)
  exact ⟨a,b,ha,hb,hab,hAdj,triangle_of_orient A' B' v q hABC hABq hBq hAq⟩

/-- Every triangle from two actual positive null contacts and the retained cusp is entirely
in the true contact hull whenever its plane majorizes the original boundary decoration. -/
theorem actual_origin_null_contact_triangle_subset (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r a b : ℝ) (ha : a ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hb : b ∈ actualOriginNullContactAbscissas Γ P Q r) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
    let v := kleinAction g Complex.I
    let W := originKleinBoundaryWeight Γ P
    let X (u : ℂ) := r * (1 - (v * star u).re)
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) →
    convexHull ℝ ({kleinAction g (finiteKleinIdeal a),
      kleinAction g (finiteKleinIdeal b),v} : Set ℂ) ⊆
      convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} := by
  intro g v W X hMaj
  have hn (x : ℝ) (hx : x ∈ actualOriginNullContactAbscissas Γ P Q r) :
      kleinAction g (finiteKleinIdeal x) ∈ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} := by
    obtain ⟨e,hSite,hxE⟩ := hx
    let M := P⁻¹ * ((e⁻¹ : Γ) : SL(2, ℝ))
    let N := M * Q
    have hEq := (actual_origin_null_support_site_relation Γ P Q p hp hP r e).2.mp hSite
    change 2 = (r * originKleinDecoration Q⁻¹) * (N 1 0)^2 at hEq
    have hN : N 1 0 ≠ 0 := by intro he; simp [he] at hEq
    change x = -(N 1 1 / N 1 0) at hxE
    rw [hxE,←originPole_of_relative_finite M Q hN]
    exact ⟨originKleinPole_norm M,hSite⟩
  have hv : ‖v‖ = 1 :=
    (kleinAction_norm_one_iff g (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hXv : X v = 0 := by
    simp only [X,Complex.star_def,Complex.mul_conj,Complex.ofReal_re]
    rw [←Complex.sq_norm,hv]
    ring
  have hV : v ∈ {u : ℂ | ‖u‖ = 1 ∧ W u = X u} := by
    refine ⟨hv,(hMaj v hv).antisymm ?_⟩
    rw [hXv]
    exact originKleinBoundaryWeight_nonneg Γ P v
  apply convexHull_mono
  intro u hu
  simp only [mem_insert_iff,mem_singleton_iff] at hu
  rcases hu with rfl | rfl | rfl
  · exact hn a ha
  · exact hn b hb
  · exact hV

end WP.V5.Brownian.BC
