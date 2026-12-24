import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinCompactContact
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinIdealFrame

/-! The intrinsic roof supports on an actual cofinite cusp surface
are physical finite-point supports or genuine other-cusp supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

private theorem kleinFace_dot (p u : ℂ) : (p * star u).re = p.re * u.re + p.im * u.im := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 2100000 in
-- The two possible causal types of nonnegative affine supports have exact physical frames.
/-- Every positive-intercept majorant of the original physical origin
decoration is either a finite-point support or a null support based at
a genuine different cusp of the same cofinite surface. -/
theorem actual_origin_affine_majorant_finite_or_other_cusp
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a : ℝ) (b : ℂ) (ha : 0 < a)
    (h : ∀ u : ℂ, ‖u‖ = 1 → originKleinBoundaryWeight Γ P u ≤ a + (b * star u).re) :
    let X (u : ℂ) := a + (b * star u).re
    (∃ (z : ℍ) (k : ℝ), 0 < k ∧ X = originKleinSupportPlane z k) ∨
    ∃ (g : Γ) (Q : SL(2, ℝ)) (d : ℝ),
      let u := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
      g ∈ primitiveParabolics Γ ∧ d ≠ 0 ∧
      (inFrame Q g = unipotent d ∨ inFrame Q g = -unipotent d) ∧
      originKleinBoundaryWeight Γ P u = 0 ∧
      X = fun q => a * (1 - (u * star q).re) := by
  intro X
  let v := -(a⁻¹ • b)
  have hb := klein_affine_slope_le_of_nonnegative_boundary a b
    (fun u hu => (originKleinBoundaryWeight_nonneg Γ P u).trans (h u hu))
  have hNorm : ‖v‖ ≤ 1 := by
    rw [show v = _ from rfl,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),
      ←div_eq_inv_mul,div_le_one ha]
    exact hb
  have hX (u : ℂ) : X u = a * (1 - (v * star u).re) := by
    dsimp only [X]
    rw [kleinFace_dot,kleinFace_dot]
    simp only [v,Complex.neg_re,Complex.neg_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    field_simp [ha.ne']
    ring
  rcases lt_or_eq_of_le hNorm with hBall | hCircle
  · let V : ball (0 : ℂ) 1 := ⟨v,by simpa only [mem_ball,dist_zero_right] using hBall⟩
    let z := kleinHomeomorph.symm V
    have hz : klein z = v := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply V)
    let k := (kleinDenom z / z.im) / a
    have hk : 0 < k := div_pos (div_pos (kleinDenom_pos _) z.im_pos) ha
    refine Or.inl ⟨z,k,hk,?_⟩
    funext u
    rw [hX,originKleinSupportPlane,hz]
    dsimp only [k]
    field_simp [ha.ne',z.im_pos.ne',(kleinDenom_pos z).ne']
  · obtain ⟨Q,hQ⟩ := actual_klein_ideal_frame_exists v hCircle
    have hMaj (u : ℂ) (hu : ‖u‖ = 1) :
        originKleinBoundaryWeight Γ P u ≤
          a * (1 - (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I * star u).re) := by
      rw [hQ,←hX]
      exact h u hu
    obtain ⟨g,S,d,hg,hd,hS,hPole⟩ :=
      actual_origin_cofinite_null_majorant_pole_is_cusp Γ hf P Q p hp hForm a ha hMaj
    rw [hQ] at hPole
    have hSelf : (v * star v).re = 1 := by
      have hSq := congrArg (fun z : ℝ => z ^ 2) hCircle
      rw [Complex.sq_norm,Complex.normSq_apply] at hSq
      rw [kleinFace_dot]
      nlinarith only [hSq]
    have hZero : originKleinBoundaryWeight Γ P v = 0 := by
      apply le_antisymm _ (originKleinBoundaryWeight_nonneg Γ P v)
      have he := h v hCircle
      change originKleinBoundaryWeight Γ P v ≤ X v at he
      rwa [hX,hSelf,sub_self,mul_zero] at he
    refine Or.inr ⟨g,S,d,hg,hd,hS,?_ ,?_⟩
    · rw [←hPole]
      exact hZero
    · funext u
      rw [←hPole]
      exact hX u

private theorem origin_positive_support_site_eq_iff (M : SL(2, ℝ)) (z : ℍ) {h : ℝ} (hh : 0 < h) :
    originKleinDecoration M = originKleinSupportPlane z h (originKleinPole M) ↔
      h = 1 / (M • z).im := by
  let d := originKleinDecoration M
  let X := (kleinDenom z / z.im) * (1 - (klein z * star (originKleinPole M)).re)
  have he : 1 / (M • z).im = X / d := origin_horocycle_inverse_height_klein M z
  change d = X / h ↔ h = 1 / (M • z).im
  rw [he]
  constructor
  · intro hEq
    have ht := (eq_div_iff hh.ne').mp hEq
    exact (eq_div_iff (originKleinDecoration_pos M).ne').mpr (by linarith only [ht])
  · intro hEq
    have ht := (eq_div_iff (originKleinDecoration_pos M).ne').mp hEq
    exact (eq_div_iff hh.ne').mpr (by linarith only [ht])

/-- The ideal contacts of a genuine positive finite-point support
are exactly the original finite nearest-site pole set. -/
theorem actual_origin_positive_support_contacts_eq_nearest (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (z : ℍ)
    (h : ℝ) (hh : 0 < h)
    (hAll : ∀ u : ℂ, ‖u‖ = 1 → originKleinBoundaryWeight Γ P u ≤ originKleinSupportPlane z h u)
    (hSome : ∃ u : ℂ, ‖u‖ = 1 ∧ originKleinBoundaryWeight Γ P u = originKleinSupportPlane z h u) :
    let M (a : Γ) := P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ))
    {u : ℂ | ‖u‖ = 1 ∧ originKleinBoundaryWeight Γ P u = originKleinSupportPlane z h u} =
      {u : ℂ | ∃ a : Γ, originKleinPole (M a) = u ∧
        ∀ b : Γ, 1 / (M a • z).im ≤ 1 / (M b • z).im} := by
  intro M
  let W := originKleinBoundaryWeight Γ P
  let X := originKleinSupportPlane z h
  have hContacts (u : ℂ) (hu : ‖u‖ = 1) (hU : W u = X u) :
      ∃ a : Γ, originKleinPole (M a) = u ∧ h = 1 / (M a • z).im := by
    by_cases hSite : ∃ a : Γ, originKleinPole (M a) = u
    · obtain ⟨a,rfl⟩ := hSite
      change originKleinBoundaryWeight Γ P (originKleinPole (M a)) = _ at hU
      rw [originKleinBoundaryWeight_at_site Γ P p hp hForm a] at hU
      exact ⟨a,rfl,(origin_positive_support_site_eq_iff (M a) z hh).mp hU⟩
    · change originKleinBoundaryWeight Γ P u = _ at hU
      rw [originKleinBoundaryWeight_off_sites Γ P u (fun b hb => hSite ⟨b,hb⟩)] at hU
      exact ((originKleinSupportPlane_pos z hh u hu.le).ne' hU.symm).elim
  have hBest (b : Γ) : h ≤ 1 / (M b • z).im := by
    have he := hAll (originKleinPole (M b)) (originKleinPole_norm (M b))
    rw [originKleinBoundaryWeight_at_site Γ P p hp hForm b] at he
    exact (originKleinDecoration_le_support_iff (M b) z hh).mp he
  ext u
  constructor
  · rintro ⟨hu,hU⟩
    obtain ⟨a,ha,hmin⟩ := hContacts u hu hU
    exact ⟨a,ha,fun b => hmin ▸ hBest b⟩
  · rintro ⟨a,rfl,hmin⟩
    obtain ⟨v,hv,hV⟩ := hSome
    obtain ⟨b,_,hB⟩ := hContacts v hv hV
    have hEq : h = 1 / (M a • z).im :=
      (hBest a).antisymm ((hmin b).trans_eq hB.symm)
    refine ⟨originKleinPole_norm (M a),?_⟩
    rw [originKleinBoundaryWeight_at_site Γ P p hp hForm a]
    exact (origin_positive_support_site_eq_iff (M a) z hh).mpr hEq

set_option maxHeartbeats 1900000 in
-- Exact planar contact hulls and physical support normal forms give a genuine face at each point.
/-- The intrinsic roof of every actual cofinite marked cusp has genuine
contact-hull coverage by finite-point nearest-site faces and by actual
other-cusp supported faces. -/
theorem actual_cofinite_origin_envelope_face_cover
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let W := originKleinBoundaryWeight Γ P
    ∃ a b c : ℝ,
      let X (u : ℂ) := a + b * u.re + c * u.im
      let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧
      X q = sInf (originKleinBoundaryMajorantValues W q) ∧
      q ∈ convexHull ℝ C ∧
      ((∃ (z : ℍ) (k : ℝ), 0 < k ∧ X = originKleinSupportPlane z k ∧ C.Finite) ∨
        ∃ (g : Γ) (Q : SL(2, ℝ)) (d : ℝ),
          let u := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
          g ∈ primitiveParabolics Γ ∧ d ≠ 0 ∧
          (inFrame Q g = unipotent d ∨ inFrame Q g = -unipotent d) ∧
          W u = 0 ∧ X = fun v => a * (1 - (u * star v).re)) := by
  intro W
  obtain ⟨a,b,c,hSup,hPos,hInf,hHull⟩ :=
    actual_origin_envelope_point_in_contact_hull Γ P p hp hForm q hq
  let X (u : ℂ) := a + b * u.re + c * u.im
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
  let B : ℂ := ⟨b,c⟩
  have hFormX (u : ℂ) : X u = a + (B * star u).re := by
    rw [kleinFace_dot]
    dsimp only [X,B]
    ring
  have hMaj (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ a + (B * star u).re := by
    rw [←hFormX]
    exact hSup u hu
  have hNorm : ‖B‖ ≤ a := klein_affine_slope_le_of_nonnegative_boundary a B
    (fun u hu => (originKleinBoundaryWeight_nonneg Γ P u).trans (hMaj u hu))
  have ha : 0 < a := by
    apply lt_of_le_of_ne ((norm_nonneg _).trans hNorm)
    intro he
    have hB : B = 0 := norm_eq_zero.mp (le_antisymm (he ▸ hNorm) (norm_nonneg _))
    have hZero : X q = 0 := by rw [hFormX,hB,←he,zero_mul,Complex.zero_re,zero_add]
    exact hPos.ne' hZero
  refine ⟨a,b,c,hSup,hInf,hHull,?_⟩
  have hEqX : (fun u => a + (B * star u).re) = X :=
    funext (fun u => (hFormX u).symm)
  have hKind := actual_origin_affine_majorant_finite_or_other_cusp Γ hf P p hp hForm a B ha hMaj
  rcases hKind with ⟨z,k,hk,hX⟩ | ⟨g,Q,d,hg,hd,hQ,hZero,hX⟩
  · rw [hEqX] at hX
    refine Or.inl ⟨z,k,hk,hX,?_⟩
    obtain ⟨u,hu,hU⟩ := (convexHull_nonempty_iff.mp ⟨q,hHull⟩ : C.Nonempty)
    have hMaj' (v : ℂ) (hv : ‖v‖ = 1) : W v ≤ originKleinSupportPlane z k v := by
      rw [←hX]
      exact hSup v hv
    have hSome : ∃ v : ℂ, ‖v‖ = 1 ∧ W v = originKleinSupportPlane z k v :=
      ⟨u,hu,hU.trans (congrFun hX u)⟩
    obtain ⟨hFinite,_⟩ := actual_origin_nearest_poles_finite Γ P p hp hForm z
    have hContact := actual_origin_positive_support_contacts_eq_nearest Γ P p hp hForm z k hk
      hMaj' hSome
    change {v : ℂ | ‖v‖ = 1 ∧ W v = originKleinSupportPlane z k v} = _ at hContact
    rw [←hX] at hContact
    change C = _ at hContact
    change C.Finite
    rw [hContact]
    exact hFinite
  · exact Or.inr ⟨g,Q,d,hg,hd,hQ,hZero,hEqX.symm.trans hX⟩

end WP.V5.Brownian.BC
