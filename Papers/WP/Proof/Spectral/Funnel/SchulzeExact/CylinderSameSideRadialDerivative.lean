import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderSameSideDisplacement
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Differentiating in the compact transition coordinate preserves
the original same-side radial and angular displacement envelope. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The original regular radial readout uses only positive square roots
and the same stable angular slope, so it has a literal cusp value. -/
def sameSideAreaRadialResponse (ell a b ξ : ℝ) : ℝ :=
  let p := Real.sqrt (ell^2+a^2)
  let q := Real.sqrt (ell^2+b^2)
  let v := a/p*q
  let d := p*q+a*b+ell^2
  4*(a-b)/d-2*(a-b)^2*(v+b)/d^2+4*v*cylinderAngularSlope ell ξ^2

theorem same_side_area_radial_response_hasDerivAt (ell a b ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x => sameSideCylinderDisplacement ell x b ξ)
      (sameSideAreaRadialResponse ell a b ξ) a := by
  let p (x : ℝ) := Real.sqrt (ell^2+x^2)
  let q := Real.sqrt (ell^2+b^2)
  let Q (x : ℝ) := p x*q
  let D (x : ℝ) := Q x+x*b+ell^2
  let v := a/p a*q
  let k := cylinderAngularSlope ell ξ
  have hp : 0 < p a := Real.sqrt_pos.mpr (by positivity)
  have hD₀ : 0 < D a := by dsimp only [D,Q,p,q]; positivity
  have hpD : HasDerivAt p (a/p a) a := by
    have hPow : HasDerivAt (fun x : ℝ => x^2) (2*a) a := by simpa using hasDerivAt_pow 2 a
    have hPos : 0 < ell^2+a^2 := by positivity
    have h := (Real.hasDerivAt_sqrt hPos.ne').comp a (hPow.const_add (ell^2))
    refine h.congr_deriv ?_
    change (1/(2*p a))*(2*a) = a/p a
    field_simp [hp.ne']
  have hQD : HasDerivAt Q v a := hpD.mul_const q
  have hLin : HasDerivAt (fun x => x*b) b a := by
    simpa only [one_mul] using (hasDerivAt_id' a).mul_const b
  have hD : HasDerivAt D (v+b) a := (hQD.add hLin).add_const _
  have hN : HasDerivAt (fun x => 2*(x-b)^2) (4*(a-b)) a := by
    have h := (hasDerivAt_pow 2 (a-b)).comp a ((hasDerivAt_id' a).sub_const b)
    simpa [Function.comp_def,show (2 : ℝ)*(2*(a-b)) = 4*(a-b) by ring] using h.const_mul 2
  have hG : HasDerivAt (fun x => 4*Q x*k^2) (4*v*k^2) a := (hQD.const_mul 4).mul_const _
  have h := (hN.div hD hD₀.ne').add hG
  refine h.congr_deriv ?_
  change ((4*(a-b))*D a - (2*(a-b)^2)*(v+b))/(D a)^2 + 4*v*k^2 =
    4*(a-b)/D a-2*(a-b)^2*(v+b)/(D a)^2+4*v*k^2
  field_simp [hD₀.ne']
  <;> ring

theorem continuousOn_same_side_area_radial_response :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ => sameSideAreaRadialResponse
      p.1 p.2.1 p.2.2.1 p.2.2.2) {p | 0 < p.2.1 ∧ 0 < p.2.2.1} := by
  let X := ℝ × ℝ × ℝ × ℝ
  let V : Set X := {p | 0 < p.2.1 ∧ 0 < p.2.2.1}
  let l (p : X) := p.1
  let a (p : X) := p.2.1
  let b (p : X) := p.2.2.1
  let t (p : X) := p.2.2.2
  let P (p : X) := Real.sqrt (l p^2+a p^2)
  let Q (p : X) := Real.sqrt (l p^2+b p^2)
  let D (p : X) := P p*Q p+a p*b p+l p^2
  let G (p : X) := a p/P p*Q p
  have hl : Continuous l := continuous_fst
  have ha : Continuous a := continuous_fst.comp continuous_snd
  have hb : Continuous b := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have ht : Continuous t := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hP : Continuous P := Real.continuous_sqrt.comp ((hl.pow 2).add (ha.pow 2))
  have hQ : Continuous Q := Real.continuous_sqrt.comp ((hl.pow 2).add (hb.pow 2))
  have hD : Continuous D := ((hP.mul hQ).add (ha.mul hb)).add (hl.pow 2)
  have hPos (p : X) (hp : p ∈ V) : 0 < P p ∧ 0 < D p := by
    have ha' : 0 < a p := hp.1
    have hb' : 0 < b p := hp.2
    dsimp only [P,D,Q]
    constructor <;> positivity
  have hG : ContinuousOn G V := (ha.continuousOn.div hP.continuousOn
    (fun p hp => (hPos p hp).1.ne')).mul hQ.continuousOn
  have hSl : Continuous (fun p : X => cylinderAngularSlope (l p) (t p)) :=
    continuous_cylinderAngularSlope.comp (hl.prodMk ht)
  have hA : ContinuousOn (fun p => 4*(a p-b p)/D p) V :=
    ((ha.sub hb).const_mul 4).continuousOn.div hD.continuousOn
      (fun p hp => (hPos p hp).2.ne')
  have hB : ContinuousOn (fun p => 2*(a p-b p)^2*(G p+b p)) V :=
    (((ha.sub hb).pow 2).const_mul 2).continuousOn.mul (hG.add hb.continuousOn)
  have hB' : ContinuousOn (fun p => 2*(a p-b p)^2*(G p+b p)/(D p)^2) V :=
    hB.div (hD.pow 2).continuousOn (fun p hp => pow_ne_zero _ (hPos p hp).2.ne')
  exact (hA.sub hB').add ((hG.const_mul 4).mul (hSl.pow 2).continuousOn)

/-- The true radial derivative on the same side of the original waist
exists at every pair of positive physical coordinates. -/
theorem same_side_displacement_radial_differentiableAt (ell a b ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DifferentiableAt ℝ (fun x => sameSideCylinderDisplacement ell x b ξ) a :=
  (same_side_area_radial_response_hasDerivAt ell a b ξ ha hb).differentiableAt

/-- The physical normal derivative is relatively bounded on either
separated side of the transition once both radial arguments are positive. -/
theorem same_side_radial_derivative_gap_bound (A d a b ell ξ : ℝ)
    (hA : 0 < A) (hd : 0 < d) (ha : A ≤ a) (hb₀ : 0 < b) (hGap : d ≤ |a-b|) :
    ‖deriv (fun x => sameSideCylinderDisplacement ell x b ξ) a‖ ≤
      (2/d+1/A) * sameSideCylinderDisplacement ell a b ξ := by
  have ha₀ := hA.trans_le ha
  have hGap₀ := hd.trans_le hGap
  have hab : a-b ≠ 0 := abs_pos.mp hGap₀
  let k := (ξ/2) * dslope Real.sinh 0 (ell*ξ/2)
  let R (x : ℝ) := Real.sqrt (ell^2+x^2)
  let Q (x : ℝ) := R x*R b
  let D (x : ℝ) := Q x+x*b+ell^2
  let V := a/R a*R b
  let W := V+b
  let f (x : ℝ) := 2*(x-b)^2/(D x)
  let g (x : ℝ) := 4*Q x*k^2
  have hR₀ : 0 < R a := Real.sqrt_pos.2 (by positivity)
  have hRb : 0 < R b := Real.sqrt_pos.2 (by positivity)
  have hD₀ : 0 < D a := by dsimp only [D,Q]; positivity
  have hAR : a^2 ≤ (R a)^2 := by
    dsimp only [R]
    rw [Real.sq_sqrt (by positivity)]
    linarith only [sq_nonneg ell]
  have hDeriv := (same_side_area_radial_response_hasDerivAt ell a b ξ ha₀ hb₀).deriv
  have hForm : sameSideAreaRadialResponse ell a b ξ =
      f a * (2/(a-b)-W/(D a)) + 4*V*k^2 := by
    change 4*(a-b)/D a-2*(a-b)^2*W/(D a)^2+4*V*k^2 = _
    dsimp only [f]
    field_simp [hD₀.ne',hab]
    ring
  rw [hForm] at hDeriv
  have hW0 : 0 ≤ W := by dsimp only [W,V]; positivity
  have hF0 : 0 ≤ f a := by dsimp only [f]; positivity
  have hG0 : 0 ≤ g a := by dsimp only [g,Q]; positivity
  have hARQ : a/R a*R b*a ≤ Q a := by
    have haR : a*a/R a ≤ R a := (div_le_iff₀ hR₀).mpr (by nlinarith only [hAR])
    calc
      _ = (a*a/R a)*R b := by ring
      _ ≤ Q a := mul_le_mul_of_nonneg_right haR hRb.le
  have hRatio : W/(D a) ≤ 1/a := by
    apply (div_le_div_iff₀ hD₀ ha₀).mpr
    dsimp only [W,V,D]
    nlinarith only [hARQ,sq_nonneg ell]
  have hVQ : V ≤ Q a/a := (le_div_iff₀ ha₀).mpr hARQ
  have hAInv : 1/a ≤ 1/A := div_le_div_of_nonneg_left zero_le_one hA ha
  have hGB : 4*V*k^2 ≤ (2/d+1/A)*g a := by
    have he : 4*(Q a/a)*k^2 = g a * (1/a) := by dsimp only [g]; ring
    calc
      _ ≤ 4*(Q a/a)*k^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVQ (by norm_num)) (sq_nonneg _)
      _ = _ := he
      _ ≤ g a*(2/d+1/A) := mul_le_mul_of_nonneg_left
        (hAInv.trans (le_add_of_nonneg_left (by positivity))) hG0
      _ = _ := mul_comm _ _
  have hCoeff : |2/(a-b)-W/(D a)| ≤ 2/d+1/A := by
    calc
      _ ≤ |2/(a-b)|+|W/(D a)| := abs_sub _ _
      _ = 2/|a-b|+W/(D a) := by
        rw [abs_div,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)),abs_of_nonneg (div_nonneg hW0 hD₀.le)]
      _ ≤ 2/d+1/A := add_le_add (div_le_div_of_nonneg_left (by norm_num) hd hGap)
        (hRatio.trans hAInv)
  rw [hDeriv]
  change ‖f a*(2/(a-b)-W/(D a)) + 4*V*k^2‖ ≤ (2/d+1/A)*(f a+g a)
  have hVA : 0 ≤ 4*V*k^2 := by dsimp only [V]; positivity
  calc
    _ ≤ ‖f a*(2/(a-b)-W/(D a))‖ + ‖4*V*k^2‖ := norm_add_le _ _
    _ = f a*|2/(a-b)-W/(D a)| + 4*V*k^2 := by
      rw [norm_mul (f a),Real.norm_eq_abs (f a),Real.norm_eq_abs (2/(a-b)-W/(D a)),
        Real.norm_eq_abs (4*V*k^2),abs_of_nonneg hF0,abs_of_nonneg hVA]
    _ ≤ f a*(2/d+1/A)+(2/d+1/A)*g a := add_le_add (mul_le_mul_of_nonneg_left hCoeff hF0) hGB
    _ = _ := by ring

/-- The radial derivative on the separated same-side funnel has a
uniform relative displacement bound, also in the parabolic limit. -/
theorem same_side_transition_displacement_radial_derivative_bound (A a b ell ξ : ℝ)
    (hA : 0 < A) (ha : A ≤ a) (hb : 2*a ≤ b) :
    ‖deriv (fun x => sameSideCylinderDisplacement ell x b ξ) a‖ ≤
      (3/A) * sameSideCylinderDisplacement ell a b ξ := by
  have hb₀ : 0 < b := by linarith
  have hGap : A ≤ |a-b| := by rw [abs_of_nonpos (by linarith)]; linarith
  have h := same_side_radial_derivative_gap_bound A A a b ell ξ hA hA ha hb₀ hGap
  convert h using 1
  ring

/-- The inward same-side derivative retains the parabolic physical
bound for the entire positive pinching family. -/
theorem same_side_inward_displacement_radial_derivative_bound (A a b ell ξ : ℝ)
    (hA : 0 < A) (ha : A ≤ a) (hb : 0 < b) (hb' : b ≤ A/2) :
    ‖deriv (fun x => sameSideCylinderDisplacement ell x b ξ) a‖ ≤
      (5/A) * sameSideCylinderDisplacement ell a b ξ := by
  have hGap : A/2 ≤ |a-b| := by rw [abs_of_nonneg (by linarith)]; linarith
  have h := same_side_radial_derivative_gap_bound A (A/2) a b ell ξ hA (half_pos hA) ha hb hGap
  convert h using 1
  field_simp [hA.ne']
  <;> ring

/-- At the actual parabolic cusp the same inward relative derivative
bound follows from the literal zero-waist displacement. -/
theorem cusp_transition_displacement_radial_derivative_bound (A a b ξ : ℝ)
    (hA : 0 < A) (ha : A ≤ a) (hb : 0 < b) (hb' : b ≤ A/2) :
    ‖deriv (fun x => sameSideCylinderDisplacement 0 x b ξ) a‖ ≤
      (5/A) * sameSideCylinderDisplacement 0 a b ξ :=
  same_side_inward_displacement_radial_derivative_bound A a b 0 ξ hA ha hb hb'

end WP.V5.Spectral.SchulzeExact
