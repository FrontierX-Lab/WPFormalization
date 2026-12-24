import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericKleinSupport
import Mathlib.Analysis.LocallyConvex.Separation

/-! On every actual marked cusp lift the intrinsic affine envelope
has a genuine minimizing plane at each finite Klein point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

private theorem klein_affine_dot (b u : ℂ) :
    (b * star u).re = b.re * u.re + b.im * u.im := by
  simp only [Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

private def kleinAffineValue (R : ℝ × ℂ) (u : ℂ) : ℝ :=
  R.1 + (R.2 * star u).re

private theorem continuous_kleinAffineValue (u : ℂ) : Continuous (kleinAffineValue · u) := by
  unfold kleinAffineValue
  fun_prop

private theorem affine_nonnegative_on_circle_slope_le (R : ℝ × ℂ)
    (h : ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ kleinAffineValue R u) :
    ‖R.2‖ ≤ R.1 := by
  by_cases hb : R.2 = 0
  · have he := h 1 (by simp)
    simpa only [kleinAffineValue,hb,norm_zero,zero_mul,Complex.zero_re,add_zero] using he
  · let b := R.2
    let a := ‖b‖
    have ha : 0 < a := norm_pos_iff.mpr hb
    let u := -(a⁻¹ • b)
    have hu : ‖u‖ = 1 := by
      rw [show u = _ from rfl,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
      exact inv_mul_cancel₀ ha.ne'
    have hSq : b.re ^ 2 + b.im ^ 2 = a ^ 2 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      ring
    have hU : (b * star u).re = -a := by
      rw [klein_affine_dot]
      simp only [u,Complex.neg_re,Complex.neg_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
      calc
        _ = -(a⁻¹ * (b.re ^ 2 + b.im ^ 2)) := by ring
        _ = -a := by rw [hSq,pow_two,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul]
    have hh := h u hu
    change 0 ≤ R.1 + (b * star u).re at hh
    rw [hU,←sub_eq_add_neg] at hh
    exact sub_nonneg.mp hh

/-- A nonnegative affine majorant on the physical ideal circle has
slope norm at most its value at the center. -/
theorem klein_affine_slope_le_of_nonnegative_boundary (a : ℝ) (b : ℂ)
    (h : ∀ u : ℂ, ‖u‖ = 1 → 0 ≤ a + (b * star u).re) :
    ‖b‖ ≤ a := affine_nonnegative_on_circle_slope_le (a,b) h

private theorem kleinAffineValue_lower_bound (R : ℝ × ℂ) {q : ℂ}
    (h : ‖R.2‖ ≤ R.1) : R.1 * (1 - ‖q‖) ≤ kleinAffineValue R q := by
  have he : -(R.2 * star q).re ≤ ‖R.2‖ * ‖q‖ := by
    have hh := neg_le_abs (R.2 * star q).re
    exact hh.trans (by simpa only [norm_mul,Complex.star_def,Complex.norm_conj] using
      Complex.abs_re_le_norm (R.2 * star q))
  have hn := mul_le_mul_of_nonneg_right h (norm_nonneg q)
  dsimp only [kleinAffineValue]
  linarith only [he,hn]

private theorem klein_support_eq_affineValue (z : ℍ) (h : ℝ) :
    originKleinSupportPlane z h = kleinAffineValue ((kleinDenom z / z.im) / h,
      -(((kleinDenom z / z.im) / h) • klein z)) := by
  funext q
  rw [kleinAffineValue,klein_affine_dot,originKleinSupportPlane,klein_affine_dot]
  simp only [Complex.neg_re,Complex.neg_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,
    div_eq_mul_inv]
  ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1900000 in
-- Positivity on the full ideal circle bounds the finite observation coefficients.
/-- The intrinsic envelope of an arbitrary actual cusp lift has a
positive minimum at every finite point, attained by an affine majorant
of the complete physical boundary decoration. -/
theorem actual_origin_boundary_affine_envelope_minimum (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let W := originKleinBoundaryWeight Γ P
    ∃ (a b c : ℝ), (∀ u : ℂ, ‖u‖ = 1 → W u ≤ a + b * u.re + c * u.im) ∧
      0 < a + b * q.re + c * q.im ∧
      a + b * q.re + c * q.im = sInf (originKleinBoundaryMajorantValues W q) := by
  intro W
  let z := UpperHalfPlane.I
  obtain ⟨e,_,hSupp,_⟩ := actual_origin_boundary_support_at_every_point Γ P p hp hForm z
  let M := P⁻¹ * ((e⁻¹ : Γ) : SL(2, ℝ))
  let h := 1 / (M • z).im
  let d := (kleinDenom z / z.im) / h
  let R₀ : ℝ × ℂ := (d,-(d • klein z))
  have h₀ (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ kleinAffineValue R₀ u := by
    rw [←klein_support_eq_affineValue z h]
    exact hSupp u hu
  let T : Set (ℝ × ℂ) :=
    {R | (∀ u : ℂ, ‖u‖ = 1 → W u ≤ kleinAffineValue R u) ∧
      kleinAffineValue R q ≤ kleinAffineValue R₀ q}
  have hTEq : T =
      (⋂ u : {u : ℂ // ‖u‖ = 1}, {R : ℝ × ℂ | W u.val ≤ kleinAffineValue R u.val}) ∩
        {R : ℝ × ℂ | kleinAffineValue R q ≤ kleinAffineValue R₀ q} := by
    ext R
    simp only [T,Set.mem_ofPred_eq,mem_inter_iff,mem_iInter,Subtype.forall]
  have hT : IsClosed T := by
    rw [hTEq]
    exact (isClosed_iInter (fun (u : {z : ℂ // ‖z‖ = 1}) =>
      isClosed_le continuous_const (continuous_kleinAffineValue u.val))).inter
      (isClosed_le (continuous_kleinAffineValue q) continuous_const)
  have hR₀ : R₀ ∈ T := ⟨h₀,le_rfl⟩
  let r := kleinAffineValue R₀ q / (1 - ‖q‖)
  have hq' : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  have hSlope (R : ℝ × ℂ) (hR : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ kleinAffineValue R u) :
      ‖R.2‖ ≤ R.1 :=
    affine_nonnegative_on_circle_slope_le R (fun u hu =>
      (originKleinBoundaryWeight_nonneg Γ P u).trans (hR u hu))
  have hBox : T ⊆ Icc (0 : ℝ) r ×ˢ closedBall (0 : ℂ) r := by
    intro R hR
    have hs := hSlope R hR.1
    have hA := (kleinAffineValue_lower_bound R hs).trans hR.2
    have hr : R.1 ≤ r := (le_div_iff₀ hq').mpr hA
    exact ⟨⟨(norm_nonneg _).trans hs,hr⟩,mem_closedBall.mpr
      (by rw [dist_zero_right]; exact hs.trans hr)⟩
  have hCompact : IsCompact T :=
    (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset hT hBox
  obtain ⟨R,hR,hMin⟩ := hCompact.exists_isMinOn ⟨R₀,hR₀⟩
    (continuous_kleinAffineValue q).continuousOn
  have hRMin (S : ℝ × ℂ)
      (hS : ∀ u : ℂ, ‖u‖ = 1 → W u ≤ kleinAffineValue S u) :
      kleinAffineValue R q ≤ kleinAffineValue S q := by
    by_cases he : kleinAffineValue S q ≤ kleinAffineValue R₀ q
    · exact hMin ⟨hS,he⟩
    · exact (hMin hR₀).trans (le_of_not_ge he)
  have hAff (u : ℂ) : kleinAffineValue R u = R.1 + R.2.re * u.re + R.2.im * u.im := by
    rw [kleinAffineValue,klein_affine_dot]
    ring
  have hSlopeR := hSlope R hR.1
  have hPos : 0 < R.1 := by
    apply lt_of_le_of_ne ((norm_nonneg _).trans hSlopeR)
    intro he
    have hB : R.2 = 0 := by
      have h := hSlopeR
      rw [←he] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    let X := P⁻¹ * ((e ⁻¹ : Γ) : SL(2, ℝ))
    have hRpos := hR.1 (originKleinPole X) (originKleinPole_norm X)
    change originKleinBoundaryWeight Γ P (originKleinPole X) ≤
      kleinAffineValue R (originKleinPole X) at hRpos
    rw [originKleinBoundaryWeight_at_site Γ P p hp hForm e] at hRpos
    simp only [kleinAffineValue,hB,←he,zero_mul,Complex.zero_re,add_zero] at hRpos
    exact (originKleinDecoration_pos X).not_ge hRpos
  refine ⟨R.1,R.2.re,R.2.im,fun u hu => (hR.1 u hu).trans_eq (hAff u),?_,?_⟩
  · rw [←hAff]
    exact (mul_pos hPos hq').trans_le (kleinAffineValue_lower_bound R hSlopeR)
  · rw [←hAff]
    let V := originKleinBoundaryMajorantValues W q
    have hMem : kleinAffineValue R q ∈ V :=
      ⟨R.1,R.2.re,R.2.im,hAff q,fun u hu => (hR.1 u hu).trans_eq (hAff u)⟩
    have hLower : ∀ x ∈ V, kleinAffineValue R q ≤ x := by
      rintro x ⟨a,b,c,rfl,hS⟩
      let S : ℝ × ℂ := (a,⟨b,c⟩)
      have hVal (u : ℂ) : kleinAffineValue S u = a + b * u.re + c * u.im := by
        rw [kleinAffineValue,klein_affine_dot]
        change a + (b * u.re + c * u.im) = _
        ring
      rw [←hVal q]
      exact hRMin S (fun u hu => (hS u hu).trans_eq (hVal u).symm)
    exact (le_csInf ⟨_,hMem⟩ hLower).antisymm (csInf_le ⟨_,hLower⟩ hMem)

private theorem real_linear_complex_coordinates (f : StrongDual ℝ ℂ) (u : ℂ) :
    f u = u.re * f 1 + u.im * f Complex.I := by
  have h : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    apply Complex.ext <;> simp
  have e := congrArg f h
  simpa only [map_add,map_smul,smul_eq_mul] using e

private theorem affine_minus_upperSemicontinuous {W : ℂ → ℝ} (hW : UpperSemicontinuous W)
    {X : ℂ → ℝ} (hX : Continuous X) : LowerSemicontinuous (fun u => X u - W u) := by
  have hNeg : LowerSemicontinuous (fun u => -W u) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    have h : (fun u => -W u) ⁻¹' Ioi a = W ⁻¹' Iio (-a) := by
      ext u
      simp only [mem_preimage,mem_Ioi,mem_Iio]
      constructor <;> intro h <;> linarith only [h]
    rw [h]
    exact hW.isOpen_preimage _
  simpa only [sub_eq_add_neg] using hX.lowerSemicontinuous.add hNeg

set_option maxHeartbeats 2150000 in
-- Minimality plus a strict separator yields a lower genuine affine majorant unless q is in the hull.
/-- At every finite observation point, an actual minimizing affine
origin envelope plane has the point in the closed convex hull of its
genuine ideal contacts. No original finite-tree chart is assumed. -/
theorem actual_origin_envelope_point_in_closed_contact_hull (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hForm : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (q : ℂ) (hq : ‖q‖ < 1) :
    let W := originKleinBoundaryWeight Γ P
    ∃ a b c : ℝ,
      let X (u : ℂ) := a + b * u.re + c * u.im
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) ∧ 0 < X q ∧
      X q = sInf (originKleinBoundaryMajorantValues W q) ∧
      q ∈ closure (convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u}) := by
  intro W
  obtain ⟨a,b,c,hSup,hPos,hInf⟩ :=
    actual_origin_boundary_affine_envelope_minimum Γ P p hp hForm q hq
  let X (u : ℂ) := a + b * u.re + c * u.im
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = X u}
  let V := originKleinBoundaryMajorantValues W q
  refine ⟨a,b,c,hSup,hPos,hInf,?_⟩
  by_contra hNot
  obtain ⟨f,s,hLess,hMore⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ C).closure isClosed_closure hNot
  let J (u : ℂ) := f u - s
  let L (u : ℂ) := X u - W u
  let K := sphere (0 : ℂ) 1 ∩ {u | J u ≤ 0}
  have hJ : Continuous J := f.continuous.sub continuous_const
  have hX : Continuous X := by dsimp only [X]; fun_prop
  have hSlack := affine_minus_upperSemicontinuous
    (actual_origin_boundary_weight_upperSemicontinuous Γ P p hp hForm) hX
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le hJ continuous_const)
  have hP (u : ℂ) (hu : u ∈ K) : 0 < L u := by
    have huN : ‖u‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hu.1
    have hNon : 0 ≤ L u := sub_nonneg.mpr (hSup u huN)
    have hNe : L u ≠ 0 := by
      intro he
      have hf : s < f u := hMore u
        (subset_closure (subset_convexHull ℝ C ⟨huN,(sub_eq_zero.mp he).symm⟩))
      exact hu.2.not_gt (sub_pos.mpr hf)
    exact lt_of_le_of_ne hNon hNe.symm
  have hUniform : ∃ η : ℝ, 0 < η ∧ ∀ u ∈ K, η ≤ L u := by
    by_cases hNe : K.Nonempty
    · obtain ⟨v,hv,hMin⟩ :=
        LowerSemicontinuousOn.exists_isMinOn hNe hK (hSlack.lowerSemicontinuousOn K)
      exact ⟨L v,hP v hv,fun u hu => hMin hu⟩
    · exact ⟨1,one_pos,fun u hu => (hNe ⟨u,hu⟩).elim⟩
  obtain ⟨η,hη,hKGap⟩ := hUniform
  have hS : (sphere (0 : ℂ) 1).Nonempty := ⟨1,by simp⟩
  obtain ⟨m,_,hMinJ⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn hS hJ.continuousOn
  let Q := 1 + |J m|
  have hQ : 0 < Q := by positivity
  let δ := η / Q
  have hδ : 0 < δ := div_pos hη hQ
  have hBound (u : ℂ) (hu : ‖u‖ = 1) : -Q ≤ J u := by
    have hm : J m ≤ J u := hMinJ (a := u) (by simpa only [mem_sphere,dist_zero_right] using hu)
    have he := neg_abs_le (J m)
    dsimp only [Q]
    linarith only [hm,he]
  have hPert (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ X u + δ * J u := by
    by_cases hU : 0 ≤ J u
    · exact (hSup u hu).trans (le_add_of_nonneg_right (mul_nonneg hδ.le hU))
    · have hGap := hKGap u ⟨by simpa only [mem_sphere,dist_zero_right] using hu,le_of_not_ge hU⟩
      have hProd := mul_le_mul_of_nonneg_left (hBound u hu) hδ.le
      have hη' : δ * (-Q) = -η := by dsimp only [δ]; field_simp [hQ.ne']
      rw [hη'] at hProd
      change η ≤ X u - W u at hGap
      linarith only [hGap,hProd]
  let a' := a - δ * s
  let b' := b + δ * f 1
  let c' := c + δ * f Complex.I
  have hAff (u : ℂ) : a' + b' * u.re + c' * u.im = X u + δ * J u := by
    dsimp only [a',b',c',X,J]
    rw [real_linear_complex_coordinates f u]
    ring
  have hMem : X q + δ * J q ∈ V :=
    ⟨a',b',c',(hAff q).symm,fun u hu => (hPert u hu).trans_eq (hAff u).symm⟩
  have hBdd : BddBelow V := by
    refine ⟨0,?_⟩
    rintro _ ⟨a₁,b₁,c₁,rfl,h₁⟩
    let R : ℝ × ℂ := (a₁,⟨b₁,c₁⟩)
    have hR (u : ℂ) : kleinAffineValue R u = a₁ + b₁ * u.re + c₁ * u.im := by
      rw [kleinAffineValue,klein_affine_dot]
      change a₁ + (b₁ * u.re + c₁ * u.im) = _
      ring
    have hNorm := affine_nonnegative_on_circle_slope_le R (by
      intro u hu
      rw [hR]
      exact (originKleinBoundaryWeight_nonneg Γ P u).trans (h₁ u hu))
    rw [←hR]
    exact (mul_nonneg ((norm_nonneg _).trans hNorm) (sub_nonneg.mpr hq.le)).trans
      (kleinAffineValue_lower_bound R hNorm)
  have hLe := csInf_le hBdd hMem
  change sInf (originKleinBoundaryMajorantValues W q) ≤ X q + δ * J q at hLe
  rw [←hInf] at hLe
  have hJNeg : J q < 0 := sub_neg.mpr hLess
  exact (not_le_of_gt (by linarith only [mul_neg_of_pos_of_neg hδ hJNeg] : X q + δ * J q < X q)) hLe

end WP.V5.Brownian.BC
