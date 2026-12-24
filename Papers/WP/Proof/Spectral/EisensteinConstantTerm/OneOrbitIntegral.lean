import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CuspFrameIncidence
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The integrals across all original integer translates of one free
cusp double coset reduce to a single explicit integral on the real line. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.V5.Task2.CriticalMoving

/-- The same exact real-line profile occurs in every width-one cusp. -/
def eisensteinRealLineKernel (s : ℂ) (t : ℝ) : ℂ :=
  ((1+t^2 : ℝ) : ℂ)^(-s)

/-- The profile is absolutely integrable throughout the initial region. -/
theorem eisensteinRealLineKernel_integrable (s : ℂ) (hs : 1 < s.re) :
    Integrable (eisensteinRealLineKernel s) := by
  have hCont : Continuous (eisensteinRealLineKernel s) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact ContinuousAt.comp (f := fun y : ℝ => 1+y^2)
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by positivity)))
      (continuous_const.add (continuous_id.pow 2)).continuousAt
  apply integrable_inv_one_add_sq.mono' hCont.aestronglyMeasurable
  apply ae_of_all
  intro x
  have h1 : 1 ≤ 1+x^2 := le_add_of_nonneg_right (sq_nonneg _)
  rw [eisensteinRealLineKernel,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re]
  calc
    _ ≤ (1+x^2 : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    _ = _ := Real.rpow_neg_one _

/-- A translated width-one term with nonzero lower-left entry has the
same real-line profile with its exact cusp scale and frame coefficient. -/
theorem actual_mobius_height_cpow_on_horocycle
    (A : SL(2,ℝ)) (hc : A 1 0 ≠ 0) (s : ℂ) (x : ℝ) (y : {y : ℝ // 0 < y}) :
    ((A • Cusps.upperPoint x y).im : ℂ)^s =
      (((A 1 0)^2 : ℝ) : ℂ)^(-s) * (y.val : ℂ)^(-s) *
        eisensteinRealLineKernel s ((x + A 1 1 / A 1 0)/y.val) := by
  let c := A 1 0
  let d := A 1 1
  let t := (x+d/c)/y.val
  have hy := y.property
  have heR : (Cusps.upperPoint x y).re = x := by simp [Cusps.upperPoint]
  have heI : (Cusps.upperPoint x y).im = y.val := by simp [Cusps.upperPoint]
  rw [actual_mobius_height,heR,heI]
  have hc' : c ≠ 0 := hc
  have htEq : t*y.val*c = c*x+d := by
    dsimp only [t]
    field_simp [hc',hy.ne']
  have hDenEq : (c*x+d)^2+(c*y.val)^2 = (c^2*y.val*(1+t^2))*y.val := by
    rw [←htEq]
    ring
  have hDP : 0 < c^2*y.val*(1+t^2) := mul_pos (mul_pos (sq_pos_of_ne_zero hc) hy) (by positivity)
  have hDen : y.val / ((c*x+d)^2+(c*y.val)^2) = (c^2*y.val*(1+t^2))⁻¹ := by
    rw [hDenEq]
    field_simp [hDP.ne',hy.ne']
  change (↑(y.val / ((c*x+d)^2+(c*y.val)^2)) : ℂ)^s = _
  rw [hDen,Complex.ofReal_inv,Complex.inv_cpow_ofReal_nonneg (by positivity)]
  rw [←Complex.cpow_neg,Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity),
    Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) hy.le]
  rfl

/-- Unfold a single free physical double coset by all its right periods.
The normalized coefficient has exactly the original (y^{1-s}) scaling. -/
theorem horocycle_free_orbit_integral
    (A : SL(2,ℝ)) (hc : A 1 0 ≠ 0) (s : ℂ) (hs : 1 < s.re)
    (y : {y : ℝ // 0 < y}) :
    HasSum (fun m : ℤ => ∫ x : ℝ in Icc (0 : ℝ) 1,
        ((A • Cusps.upperPoint (x+m) y).im : ℂ)^s)
      ((((A 1 0)^2 : ℝ) : ℂ)^(-s) * (y.val : ℂ)^(1-s) * ∫ t, eisensteinRealLineKernel s t) := by
  let f := fun x : ℝ => ((A • Cusps.upperPoint x y).im : ℂ)^s
  let b := A 1 1 / A 1 0
  let k := eisensteinRealLineKernel s
  let C := (((A 1 0)^2 : ℝ) : ℂ)^(-s) * (y.val : ℂ)^(-s)
  have hform (x : ℝ) : f x = C * k ((x+b)/y.val) :=
    actual_mobius_height_cpow_on_horocycle A hc s x y
  have hg := eisensteinRealLineKernel_integrable s hs
  have hg₁ : Integrable (fun x : ℝ => k (y.val⁻¹*x)) :=
    hg.comp_mul_left' (inv_ne_zero y.property.ne')
  have hg₂ : Integrable (fun x : ℝ => k ((x+b)/y.val)) := by
    simpa only [div_eq_inv_mul] using hg₁.comp_add_right b
  have hf : Integrable f := (hg₂.const_mul C).congr (ae_of_all _ (fun x => (hform x).symm))
  have hone : (∫ x, f x) = (((A 1 0)^2 : ℝ) : ℂ)^(-s) * (y.val : ℂ)^(1-s) * ∫ t, k t := by
    have hk : (∫ x : ℝ, k ((x+b)/y.val)) = y.val • ∫ t, k t := by
      simp only [div_eq_inv_mul]
      calc
        (∫ x : ℝ, k (y.val⁻¹*(x+b))) = ∫ x : ℝ, k (y.val⁻¹*x) :=
          integral_add_right_eq_self (μ := volume) (fun x => k (y.val⁻¹*x)) b
        _ = _ := by rw [Measure.integral_comp_inv_mul_left,abs_of_pos y.property]
    have hfun : f = fun x => C * k ((x+b)/y.val) := funext hform
    rw [hfun,integral_const_mul,hk,sub_eq_add_neg,Complex.cpow_add _ _ (by exact_mod_cast y.property.ne'),
      Complex.cpow_one]
    change C * ((y.val : ℂ) * (∫ t, k t)) = _
    dsimp only [C]
    ring
  rw [←hone]
  have h := hf.hasSum_intervalIntegral_comp_add_int
  simpa only [f, intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := 1) zero_le_one,
    integral_Icc_eq_integral_Ioc] using h

#print axioms eisensteinRealLineKernel_integrable
#print axioms horocycle_free_orbit_integral

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
