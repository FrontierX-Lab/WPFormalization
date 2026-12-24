import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleContour

/-! The original spectral Lax coefficient at the negative deformation
parameter splits into the explicit double-turning model and a residual
expressed in the actual scalar and its derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Matrix
open PainleveKapaevActual PainleveInfinityActual PainleveSpectralActual
open scoped Matrix.Norms.Elementwise

/-- The Lax coefficient obtained from the literal double-turning
algebraic profile at the original negative deformation parameter. -/
def saddleLaxModel (a : ℝ) (lam : ℂ) : Mat2 :=
  !![0, 2 * (lam - a) * (lam + 2 * a); 2 * (lam - a), 0]

/-- The residual depends on the actual Painlevé value at the original
parameter, without an assumption about the size of either entry. -/
def actualSaddleLaxResidual (k : ℤ) (a : ℝ) (lam : ℂ) : Mat2 :=
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let z := deriv (actualKapaevY k) x
  !![-z, 2 * (y - a) * (lam + y + a); -2 * (y - a), z]

theorem actualLaxA_eq_saddle_model_add (k : ℤ) (a : ℝ) (lam : ℂ) :
    actualLaxA k lam (-6 * (a : ℂ) ^ 2) =
      saddleLaxModel a lam + actualSaddleLaxResidual k a lam := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [actualLaxA, saddleLaxModel, actualSaddleLaxResidual]
  all_goals ring

/-- The derivative of the original model phase has the literal
double-turning factor on its specified slit branch. -/
theorem kapaevG_hasDerivAt_saddle (a : ℝ) {lam : ℂ} (h : lam + 2 * a ∈ slitPlane) :
    HasDerivAt (kapaevG a) (2 * (lam - a) * branchRoot (lam + 2 * a)) lam := by
  let u := branchRoot (lam + 2 * a)
  have hu : u ≠ 0 := branchRoot_ne_zero (slitPlane_ne_zero h)
  have hlin : HasDerivAt (fun w : ℂ => w + 2 * (a : ℂ)) 1 lam :=
    (hasDerivAt_id lam).add_const (2 * (a : ℂ))
  have hr : HasDerivAt (fun w => branchRoot (w + 2 * a)) (1 / (2 * u)) lam := by
    simpa only [Function.comp_def, mul_one] using (branchRoot_hasDerivAt h).comp lam hlin
  have hb : kapaevG a = fun w => (4 / 5 : ℂ) * branchRoot (w + 2 * a) ^ 5 -
      4 * (a : ℂ) * branchRoot (w + 2 * a) ^ 3 :=
    funext (kapaevG_root_form a)
  rw [hb]
  apply (((hr.pow 5).const_mul (4 / 5 : ℂ)).sub
    ((hr.pow 3).const_mul (4 * (a : ℂ)))).congr_deriv
  have he : u ^ 2 = lam + 2 * a := branchRoot_sq _
  change (4 / 5 : ℂ) * (5 * u ^ 4 * (1 / (2 * u))) -
      4 * (a : ℂ) * (3 * u ^ 2 * (1 / (2 * u))) = 2 * (lam - a) * u
  field_simp [hu]
  linear_combination (4 : ℂ) * he

/-- The shifted original quarter-root gauge diagonalizes the exact
double-turning model with its true analytic phase derivative. -/
theorem saddleLaxModel_branchGauge (a : ℝ) {lam : ℂ}
    (h : lam + 2 * a ∈ slitPlane) :
    saddleLaxModel a lam * branchGauge (lam + 2 * a) =
      branchGauge (lam + 2 * a) * (deriv (kapaevG a) lam • sigma3) := by
  let q := branchQuarter (lam + 2 * a)
  have hq : q ≠ 0 := branchQuarter_ne_zero (slitPlane_ne_zero h)
  have hqEq : q = branchQuarter (lam + 2 * a) := rfl
  have hq₂ : q ^ 2 = branchRoot (lam + 2 * a) := branchQuarter_sq _
  have hq₄ : q ^ 4 = lam + 2 * a := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hq₂, branchRoot_sq]
  rw [(kapaevG_hasDerivAt_saddle a h).deriv, ← hq₂]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [saddleLaxModel, branchGauge, infinityUnit, sigma3, Matrix.mul_apply,
      Fin.sum_univ_two]
  all_goals simp only [← hqEq]
  all_goals field_simp [hq, sqrtTwo_ne_zero]
  all_goals ring_nf
  all_goals rw [hq₄]
  all_goals ring

/-- The original spectral equation in the shifted double-turning gauge,
including its true derivative and the exact original residual. -/
theorem actual_saddle_gauge_coefficient (k : ℤ) (a : ℝ) {lam : ℂ}
    (h : lam + 2 * a ∈ slitPlane) :
    branchGaugeInv (lam + 2 * a) * actualLaxA k lam (-6 * (a : ℂ) ^ 2) *
        branchGauge (lam + 2 * a) -
      branchGaugeInv (lam + 2 * a) * deriv (fun w : ℂ => branchGauge (w + 2 * a)) lam =
      deriv (kapaevG a) lam • sigma3 +
      branchGaugeInv (lam + 2 * a) * actualSaddleLaxResidual k a lam *
        branchGauge (lam + 2 * a) -
      branchGaugeInv (lam + 2 * a) * deriv (fun w : ℂ => branchGauge (w + 2 * a)) lam := by
  rw [actualLaxA_eq_saddle_model_add, mul_add, add_mul,
    mul_assoc (branchGaugeInv (lam + 2 * a)) (saddleLaxModel a lam),
    saddleLaxModel_branchGauge a h, ← mul_assoc (branchGaugeInv (lam + 2 * a)),
    (branchGauge_inverse (slitPlane_ne_zero h)).1, one_mul]

/-- The shifted original gauge has the exact inverse-distance
connection coefficient on its literal slit domain. -/
lemma saddleBranchGauge_log_derivative (a : ℝ) {lam : ℂ}
    (h : lam + 2 * a ∈ slitPlane) :
    branchGaugeInv (lam + 2 * a) * deriv (fun w : ℂ => branchGauge (w + 2 * a)) lam =
      (1 / (4 * (lam + 2 * a))) • sigma1 := by
  let z := lam + 2 * (a : ℂ)
  let q := branchQuarter z
  let c := 1 / (4 * z)
  have hz : z ≠ 0 := slitPlane_ne_zero h
  have hq : q ≠ 0 := branchQuarter_ne_zero hz
  have hlin : HasDerivAt (fun w : ℂ => w + 2 * (a : ℂ)) 1 lam :=
    (hasDerivAt_id lam).add_const (2 * (a : ℂ))
  have hb : HasDerivAt (fun w => branchGauge (w + 2 * a))
      (!![q / (4 * z), 0; 0, -(q / (4 * z)) / q ^ 2] * infinityUnit) lam := by
    simpa only [Function.comp_def, one_smul] using (branchGauge_hasDerivAt h).scomp lam hlin
  rw [hb.deriv]
  change (infinityUnit * !![q⁻¹, 0; 0, q]) *
      (!![q / (4 * z), 0; 0, -(q / (4 * z)) / q ^ 2] * infinityUnit) = c • sigma1
  have hD : (!![q⁻¹, 0; 0, q] : Mat2) *
      !![q / (4 * z), 0; 0, -(q / (4 * z)) / q ^ 2] = c • sigma3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c, sigma3, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [hq, hz]
  rw [mul_assoc, ← mul_assoc _ _ infinityUnit, hD]
  have hU : infinityUnit * (sigma3 * infinityUnit) = sigma1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [infinityUnit, sigma3, sigma1, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [sqrtTwo_ne_zero]
    all_goals ring_nf
    all_goals simp only [sqrtTwo_sq]
  rw [Matrix.smul_mul, Matrix.mul_smul, hU]

/-- The residual in the shifted gauge uses the original scalar deviation
with both exact inverse branch-root factors visible. -/
theorem actualSaddleLaxResidual_shifted_gauge (k : ℤ) (a : ℝ) {lam : ℂ}
    (h : lam + 2 * a ∈ slitPlane) :
    let x := -6 * (a : ℂ) ^ 2
    let u := branchRoot (lam + 2 * a)
    let y := actualKapaevY k x
    let v := deriv (actualKapaevY k) x
    branchGaugeInv (lam + 2 * a) * actualSaddleLaxResidual k a lam * branchGauge (lam + 2 * a) =
      infinityUnit *
        !![-v, 2 * (y - a) * (lam + y + a) / u; -2 * (y - a) * u, v] * infinityUnit := by
  let q := branchQuarter (lam + 2 * a)
  let x := -6 * (a : ℂ) ^ 2
  let y := actualKapaevY k x
  let v := deriv (actualKapaevY k) x
  have hq : q ≠ 0 := branchQuarter_ne_zero (slitPlane_ne_zero h)
  have hq₂ : q ^ 2 = branchRoot (lam + 2 * a) := branchQuarter_sq _
  unfold branchGaugeInv branchGauge actualSaddleLaxResidual
  change (infinityUnit * !![q⁻¹, 0; 0, q]) * !![-v, 2 * (y-a) * (lam+y+a); -2 * (y-a), v] *
    (!![q, 0; 0, q⁻¹] * infinityUnit) =
    infinityUnit * !![-v, 2 * (y-a) * (lam+y+a) / branchRoot (lam+2*a);
      -2 * (y-a) * branchRoot (lam+2*a), v] * infinityUnit
  have hm : (!![q⁻¹, 0; 0, q] : Mat2) * !![-v, 2 * (y-a) * (lam+y+a); -2 * (y-a), v] *
      !![q, 0; 0, q⁻¹] =
        !![-v, 2 * (y-a) * (lam+y+a) / q^2; -2 * (y-a) * q^2, v] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    all_goals field_simp [hq]
  rw [← hq₂, ← hm]
  simp only [mul_assoc]

end WP.Analysis.PainleveKapaevSaddleActual
