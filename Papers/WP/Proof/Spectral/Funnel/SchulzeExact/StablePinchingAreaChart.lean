import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A literal affine normalization of the signed Fermi chart has a
continuous unit-width cusp limit in the physical area coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

private def expRatio (x : ℝ) : ℝ := dslope Real.exp 0 x

private def sinhRatio (x : ℝ) : ℝ := dslope (fun t => 2 * Real.sinh (t / 2)) 0 x

private theorem expRatio_continuous : Continuous expRatio := by
  apply continuousOn_univ.mp
  exact (continuousOn_dslope univ_mem).mpr
    ⟨Real.continuous_exp.continuousOn, (Real.hasDerivAt_exp 0).differentiableAt⟩

private theorem sinhRatio_continuous : Continuous sinhRatio := by
  apply continuousOn_univ.mp
  apply (continuousOn_dslope univ_mem).mpr
  refine ⟨(Real.continuous_sinh.comp (continuous_id.div_const 2)).const_mul 2 |>.continuousOn, ?_⟩
  fun_prop

private theorem expRatio_zero : expRatio 0 = 1 := by simp [expRatio,dslope_same]

private theorem sinhRatio_zero : sinhRatio 0 = 1 := by
  have h := (((Real.hasDerivAt_sinh (0 / 2)).comp 0
    ((hasDerivAt_id' (0 : ℝ)).div_const 2)).const_mul 2).deriv
  simp only [sinhRatio,dslope_same]
  simpa [Function.comp_def] using h

private theorem expRatio_mul (x : ℝ) : x * expRatio x = Real.exp x - 1 := by
  simpa only [expRatio,sub_zero,smul_eq_mul,Real.exp_zero] using sub_smul_dslope Real.exp 0 x

private theorem sinhRatio_mul (x : ℝ) : x * sinhRatio x = 2 * Real.sinh (x / 2) := by
  simpa only [sinhRatio,sub_zero,smul_eq_mul,zero_div,Real.sinh_zero,mul_zero] using
    sub_smul_dslope (fun t : ℝ => 2 * Real.sinh (t / 2)) 0 x

private theorem sinhRatio_pos (x : ℝ) (hx : 0 ≤ x) : 0 < sinhRatio x := by
  rcases hx.eq_or_lt with hx | hx
  · rw [← hx,sinhRatio_zero]
    norm_num
  · have h : 0 < x * sinhRatio x := by
      rw [sinhRatio_mul]
      exact mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by positivity))
    exact pos_of_mul_pos_right h hx.le

/-- Stable Fermi coordinates in the frame where the original deck map
is `z ↦ exp(ℓ) * z + exp(ℓ/2)`. The fixed-side `a` coordinate is positive. -/
def stablePinchingAreaChart (ℓ a t : ℝ) : ℂ :=
  let q := Real.sqrt (ℓ^2+a^2)
  ⟨(t * expRatio (ℓ*t) - Real.exp (ℓ*t) * (ℓ/(q*(q+a)))) / sinhRatio ℓ,
    Real.exp (ℓ*t) / (sinhRatio ℓ * q)⟩

/-- The stable chart gives genuine points of the original half-plane on
the retained side, also when the waist vanishes. -/
def stablePinchingAreaPoint (ℓ a t : ℝ) (hℓ : 0 ≤ ℓ) (ha : 0 < a) : ℍ :=
  ⟨stablePinchingAreaChart ℓ a t, div_pos (Real.exp_pos _)
    (mul_pos (sinhRatio_pos ℓ hℓ) (Real.sqrt_pos.mpr
      (add_pos_of_nonneg_of_pos (sq_nonneg ℓ) (sq_pos_of_pos ha))))⟩

/-- The stable chart reads the literal period-one cusp at zero waist. -/
theorem stable_pinching_area_chart_zero (a t : ℝ) (ha : 0 < a) :
    stablePinchingAreaChart 0 a t = ⟨t,a⁻¹⟩ := by
  apply Complex.ext <;>
    simp [stablePinchingAreaChart,expRatio_zero,sinhRatio_zero,Real.sqrt_sq_eq_abs,abs_of_pos ha]

/-- The common physical area chart is jointly continuous through the
opening even though the axis-frame translation itself is unbounded. -/
theorem stable_pinching_area_chart_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => stablePinchingAreaChart p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2.1} := by
  let V : Set (ℝ × ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 < p.2.1}
  let l (p : ℝ × ℝ × ℝ) := p.1
  let a (p : ℝ × ℝ × ℝ) := p.2.1
  let t (p : ℝ × ℝ × ℝ) := p.2.2
  let Q (p : ℝ × ℝ × ℝ) := Real.sqrt (l p^2+a p^2)
  let d (p : ℝ × ℝ × ℝ) := sinhRatio (l p)
  let L (p : ℝ × ℝ × ℝ) := l p*t p
  have hl : Continuous l := continuous_fst
  have ha : Continuous a := continuous_fst.comp continuous_snd
  have ht : Continuous t := continuous_snd.comp continuous_snd
  have hL : Continuous L := hl.mul ht
  have hQ : Continuous Q := Real.continuous_sqrt.comp ((hl.pow 2).add (ha.pow 2))
  have hd : Continuous d := sinhRatio_continuous.comp hl
  have hD (p : ℝ × ℝ × ℝ) (hp : p ∈ V) : 0 < d p := sinhRatio_pos _ hp.1
  have hQR (p : ℝ × ℝ × ℝ) (hp : p ∈ V) : 0 < Q p := Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hp.2))
  have hN (p : ℝ × ℝ × ℝ) (hp : p ∈ V) : Q p*(Q p+a p) ≠ 0 :=
    (mul_pos (hQR p hp) (add_pos (hQR p hp) hp.2)).ne'
  have hExp : Continuous (fun p => Real.exp (L p)) := Real.continuous_exp.comp hL
  have hSlope : Continuous (fun p => expRatio (L p)) := expRatio_continuous.comp hL
  have hFrac := hl.continuousOn.div (hQ.mul (hQ.add ha)).continuousOn hN
  have hX := ((ht.mul hSlope).continuousOn.sub (hExp.continuousOn.mul hFrac)).div hd.continuousOn
    (fun p hp => (hD p hp).ne')
  have hY := hExp.continuousOn.div (hd.mul hQ).continuousOn
    (fun p hp => (mul_pos (hD p hp) (hQR p hp)).ne')
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hX.prodMk hY)

/-- In positive waist the stable formulas are exactly the affine
normalization of the physical Fermi point. -/
theorem stable_pinching_area_chart_positive (ℓ a t : ℝ) (hℓ : 0 < ℓ) (ha : 0 < a) :
    let q := Real.sqrt (ℓ^2+a^2)
    let c := 2 * Real.sinh (ℓ/2)
    stablePinchingAreaChart ℓ a t =
      ⟨(Real.exp (ℓ*t) * a/q-1)/c, Real.exp (ℓ*t) * ℓ/(c*q)⟩ := by
  dsimp only
  let q := Real.sqrt (ℓ^2+a^2)
  let c := 2 * Real.sinh (ℓ/2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2 = ℓ^2+a^2 := Real.sq_sqrt (by positivity)
  have hc : c = ℓ*sinhRatio ℓ := (sinhRatio_mul ℓ).symm
  have hCancel : a/q-1 = -(ℓ^2/(q*(q+a))) := by
    field_simp [hq.ne',(add_pos hq ha).ne']
    nlinarith only [hq2]
  have hExp := expRatio_mul (ℓ*t)
  apply Complex.ext
  · change (t*expRatio (ℓ*t)-Real.exp (ℓ*t)*(ℓ/(q*(q+a))))/sinhRatio ℓ = _
    have hDiff : Real.exp (ℓ*t)*a/q-1 =
        (Real.exp (ℓ*t)-1)+Real.exp (ℓ*t)*(a/q-1) := by ring
    change _ = (Real.exp (ℓ*t)*a/q-1)/c
    rw [hDiff,← hExp,hCancel,hc]
    field_simp [hℓ.ne',hq.ne',(add_pos hq ha).ne',(sinhRatio_pos ℓ hℓ.le).ne']
    <;> ring
  · change Real.exp (ℓ*t)/(sinhRatio ℓ*q) = Real.exp (ℓ*t)*ℓ/(c*q)
    rw [hc]
    field_simp [hℓ.ne',hq.ne',(sinhRatio_pos ℓ hℓ.le).ne']

private def logRatio (x : ℝ) : ℝ := dslope (fun q => Real.log (1+q)) 0 x

private theorem logRatio_continuousOn : ContinuousOn logRatio (Ioi (-1 : ℝ)) := by
  apply (continuousOn_dslope (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))).mpr
  constructor
  · intro x hx
    have hp : 0 < 1+x := by linarith [mem_Ioi.mp hx]
    exact ((Real.continuousAt_log hp.ne').comp (continuous_const.add continuous_id).continuousAt).continuousWithinAt
  · exact ((Real.hasDerivAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).comp 0
      ((hasDerivAt_id' (0 : ℝ)).const_add 1)).differentiableAt

private theorem logRatio_mul (x : ℝ) : x * logRatio x = Real.log (1+x) := by
  simpa only [logRatio,sub_zero,smul_eq_mul,add_zero,Real.log_one] using
    sub_smul_dslope (fun q : ℝ => Real.log (1+q)) 0 x

/-- Inverse coordinates on a fixed original plane chart. The logarithmic
angular readout is written in divided-slope form at the cusp. -/
def stablePinchingInverseCoords (ℓ : ℝ) (w : ℂ) : ℝ × ℝ :=
  let c := 2*Real.sinh (ℓ/2)
  let d := sinhRatio ℓ
  let x := 2*w.re+c*(w.re^2+w.im^2)
  ((1+c*w.re)/(d*w.im),(d/2)*x*logRatio (c*x))

/-- The original upper-half-plane transition readouts converge in the
same fixed physical chart, including the inverse angular coordinate. -/
theorem stable_pinching_inverse_coords_continuousOn :
    ContinuousOn (fun p : ℝ × ℂ => stablePinchingInverseCoords p.1 p.2)
      {p : ℝ × ℂ | 0 ≤ p.1 ∧ 0 < p.2.im} := by
  let V : Set (ℝ × ℂ) := {p | 0 ≤ p.1 ∧ 0 < p.2.im}
  let c (p : ℝ × ℂ) := 2*Real.sinh (p.1/2)
  let d (p : ℝ × ℂ) := sinhRatio p.1
  let x (p : ℝ × ℂ) := 2*p.2.re+c p*(p.2.re^2+p.2.im^2)
  have hc : Continuous c := (Real.continuous_sinh.comp (continuous_fst.div_const 2)).const_mul 2
  have hd : Continuous d := sinhRatio_continuous.comp continuous_fst
  have hRe : Continuous (fun p : ℝ × ℂ => p.2.re) := Complex.continuous_re.comp continuous_snd
  have hIm : Continuous (fun p : ℝ × ℂ => p.2.im) := Complex.continuous_im.comp continuous_snd
  have hx : Continuous x := (hRe.const_mul 2).add (hc.mul ((hRe.pow 2).add (hIm.pow 2)))
  have hRange (p : ℝ × ℂ) (hp : p ∈ V) : c p*x p ∈ Ioi (-1 : ℝ) := by
    have hEq : 1+c p*x p = (1+c p*p.2.re)^2 + (c p*p.2.im)^2 := by dsimp only [x]; ring
    have hP : 0 < 1+c p*x p := by
      rw [hEq]
      by_cases hz : c p = 0
      · simp [hz]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hz hp.2.ne'))
    exact mem_Ioi.mpr (by linarith)
  have hA : ContinuousOn (fun p => (1+c p*p.2.re)/(d p*p.2.im)) V :=
    (continuous_const.add (hc.mul hRe)).continuousOn.div (hd.mul hIm).continuousOn
      (fun p hp => (mul_pos (sinhRatio_pos _ hp.1) hp.2).ne')
  have hT : ContinuousOn (fun p => (d p/2)*x p*logRatio (c p*x p)) V :=
    ((hd.div_const 2).mul hx).continuousOn.mul
    (logRatio_continuousOn.comp (hc.mul hx).continuousOn hRange)
  exact hA.prodMk hT

/-- At zero, the inverse readout is exactly the physical height inverse
and the literal unit-period horizontal parameter. -/
theorem stable_pinching_inverse_coords_zero (w : ℂ) :
    stablePinchingInverseCoords 0 w = (w.im⁻¹,w.re) := by
  have h := (((Real.hasDerivAt_log (by norm_num : (1 + 0 : ℝ) ≠ 0)).comp 0
    ((hasDerivAt_id' (0 : ℝ)).const_add 1))).deriv
  have hL : logRatio 0 = 1 := by simpa [logRatio,dslope_same,Function.comp_def] using h
  apply Prod.ext <;>
    simp only [stablePinchingInverseCoords,zero_div,Real.sinh_zero,mul_zero,zero_mul,sinhRatio_zero,
      add_zero,one_mul,one_div,hL,mul_one]
  ring

/-- The fixed-plane transition readouts are actual inverses of the
physical area parametrization on the retained side. -/
theorem stable_pinching_inverse_coords_chart (ℓ a t : ℝ) (hℓ : 0 ≤ ℓ) (ha : 0 < a) :
    stablePinchingInverseCoords ℓ (stablePinchingAreaChart ℓ a t) = (a,t) := by
  rcases hℓ.eq_or_lt with h | h
  · rw [← h,stable_pinching_area_chart_zero _ _ ha,stable_pinching_inverse_coords_zero]
    exact Prod.ext (inv_inv a) rfl
  let c := 2*Real.sinh (ℓ/2)
  let d := sinhRatio ℓ
  let q := Real.sqrt (ℓ^2+a^2)
  let E := Real.exp (ℓ*t)
  let w := stablePinchingAreaChart ℓ a t
  let X := 2*w.re+c*(w.re^2+w.im^2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2 = ℓ^2+a^2 := Real.sq_sqrt (by positivity)
  have hd : 0 < d := sinhRatio_pos _ h.le
  have hE : 0 < E := Real.exp_pos _
  have hc : c = ℓ*d := (sinhRatio_mul ℓ).symm
  have hc0 : c ≠ 0 := by rw [hc]; exact mul_ne_zero h.ne' hd.ne'
  have hw : w = ⟨(E*a/q-1)/c,E*ℓ/(c*q)⟩ := stable_pinching_area_chart_positive _ _ _ h ha
  have hRe : 1+c*w.re = E*a/q := by
    rw [hw]
    change 1+c*((E*a/q-1)/c) = _
    field_simp [hc0]
    ring
  have hIm : c*w.im = E*ℓ/q := by
    rw [hw]
    change c*(E*ℓ/(c*q)) = _
    field_simp [hc0,hq.ne']
  have hXi : 1+c*X = E^2 := by
    calc
      _ = (1+c*w.re)^2+(c*w.im)^2 := by dsimp only [X]; ring
      _ = E^2*((a^2+ℓ^2)/q^2) := by rw [hRe,hIm]; ring
      _ = _ := by rw [add_comm,← hq2,div_self (pow_ne_zero _ hq.ne'),mul_one]
  apply Prod.ext
  · change (1+c*w.re)/(d*w.im) = a
    rw [hRe,hw]
    change (E*a/q)/(d*(E*ℓ/(c*q))) = a
    rw [hc]
    field_simp [h.ne',hd.ne',hq.ne',hE.ne']
  · change (d/2)*X*logRatio (c*X) = t
    have hLog : c*X*logRatio (c*X) = 2*(ℓ*t) := by
      rw [logRatio_mul,hXi,pow_two,Real.log_mul hE.ne' hE.ne']
      dsimp only [E]
      rw [Real.log_exp]
      ring
    have hEq : (d/2)*X*logRatio (c*X) = (c*X*logRatio (c*X))/(2*ℓ) := by
      rw [hc]
      field_simp [h.ne']
      <;> ring
    rw [hEq,hLog]
    field_simp [h.ne']

end WP.V5.Spectral.SchulzeExact
