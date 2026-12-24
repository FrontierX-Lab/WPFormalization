import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderOppositeSideDisplacement

/-! The complete cross-waist physical Green row has a lower displacement
bound even in the shrinking band adjacent to the short geodesic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar

/-- Original opposite-side displacement in the fixed signed physical
area coordinate, written using positive distances from the waist. -/
def acrossWaistAreaDisplacement (ell a b ξ : ℝ) : ℝ :=
  2 * ((Real.sqrt (ell^2+a^2)*Real.sqrt (ell^2+b^2)*Real.cosh (ell*ξ)+a*b)/ell^2-1)

/-- The fixed-area expression is exactly the actual lifted distance for
points in different sides of the original Fermi cylinder. -/
theorem across_waist_area_displacement_at_fermi (ell a b x y : ℝ) (hEll : 0 < ell) :
    2*(Real.cosh (dist (fermiPoint (-(Real.arsinh (a/ell))) (ell*x))
      (fermiPoint (Real.arsinh (b/ell)) (ell*y)))-1) = acrossWaistAreaDisplacement ell a b (x-y) := by
  rw [fermi_cosh_distance_of_coordinates,Real.cosh_neg,Real.sinh_neg,Real.sinh_arsinh,Real.sinh_arsinh]
  have hC (t : ℝ) : Real.cosh (Real.arsinh (t/ell)) = Real.sqrt (ell^2+t^2)/ell := by
    have h := show 1+t^2/ell^2 = (ell^2+t^2)/ell^2 by field_simp [hEll.ne']
    rw [Real.cosh_arsinh,div_pow,h,Real.sqrt_div (by positivity),Real.sqrt_sq hEll.le]
  rw [hC,hC,show ell*x-ell*y = ell*(x-y) by ring]
  unfold acrossWaistAreaDisplacement
  field_simp [hEll.ne']
  <;> ring

/-- The complete opposite-side distance has one bound valid all the way
to the original waist in the second physical coordinate. -/
theorem across_waist_area_displacement_inward_lower (A ell a b ξ : ℝ)
    (hEll : 0 < ell) (hEllA : 2*ell ≤ A) (ha : A ≤ a) (hb : 0 ≤ b) :
    let q := Real.sqrt (ell^2+b^2)
    a*q*(ell⁻¹^2+ξ^2) ≤ acrossWaistAreaDisplacement ell a b ξ := by
  dsimp only
  let q := Real.sqrt (ell^2+b^2)
  let p := Real.sqrt (ell^2+a^2) * q
  have ha₀ : 0 < a := (by positivity : 0 < 2*ell).trans_le (hEllA.trans ha)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqEll : ell ≤ q := (Real.le_sqrt hEll.le (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg b))
  have hα : a ≤ Real.sqrt (ell^2+a^2) := (Real.le_sqrt ha₀.le (by positivity)).mpr
    (le_add_of_nonneg_left (sq_nonneg ell))
  have hp : a*q ≤ p := mul_le_mul_of_nonneg_right hα hq.le
  have hp₀ : 0 ≤ p := (mul_nonneg ha₀.le hq.le).trans hp
  have hpEll : 2*ell^2 ≤ p := by
    calc
      _ = (2*ell)*ell := by ring
      _ ≤ a*q := mul_le_mul (hEllA.trans ha) hqEll hEll.le ha₀.le
      _ ≤ p := hp
  let d := ell*ξ
  have hSinh : (d/2)^2 ≤ Real.sinh (d/2)^2 := by
    by_cases h : 0 ≤ d/2
    · exact (sq_le_sq₀ h (Real.sinh_nonneg_iff.mpr h)).mpr (Real.self_le_sinh_iff.mpr h)
    · have hn : 0 ≤ -(d/2) := neg_nonneg.mpr (le_of_not_ge h)
      simpa only [Real.sinh_neg,neg_sq] using
        (sq_le_sq₀ hn (Real.sinh_nonneg_iff.mpr hn)).mpr (Real.self_le_sinh_iff.mpr hn)
  have hC : 1+d^2/2 ≤ Real.cosh d := by
    have h := Real.cosh_two_mul (d/2)
    rw [show 2*(d/2)=d by ring] at h
    nlinarith only [h,hSinh,Real.cosh_sq_sub_sinh_sq (d/2)]
  have hNonneg : 0 ≤ 1+d^2 := by positivity
  have hBound : a*q*(1+d^2) ≤ 2*(p*Real.cosh d+a*b-ell^2) := by
    have hC' := mul_le_mul_of_nonneg_left hC hp₀
    have hP' := mul_le_mul_of_nonneg_right hp hNonneg
    nlinarith only [hC',hP',hpEll,mul_nonneg ha₀.le hb]
  have hFormula : a*q*(ell⁻¹^2+ξ^2) = a*q*(1+d^2)/ell^2 := by
    dsimp only [d]
    field_simp [hEll.ne']
  rw [hFormula]
  change _ ≤ 2*((p*Real.cosh d+a*b)/ell^2-1)
  refine (div_le_div_of_nonneg_right hBound (sq_nonneg ell)).trans_eq ?_
  field_simp [hEll.ne']

/-- The true compact-transition radial derivative of the cross-waist
displacement has its explicit fixed-area expression. -/
theorem across_waist_area_displacement_hasDerivAt (ell a b ξ : ℝ) (hEll : 0 < ell) :
    let A := Real.sqrt (ell^2+a^2)
    let B := Real.sqrt (ell^2+b^2)
    HasDerivAt (fun x => acrossWaistAreaDisplacement ell x b ξ)
      (2*((a/A)*B*Real.cosh (ell*ξ)+b)/ell^2) a := by
  dsimp only
  have hRa : 0 < ell^2+a^2 := by positivity
  have hS : HasDerivAt (fun x : ℝ => ell^2+x^2) (2*a) a := by
    have h : HasDerivAt (fun x : ℝ => x^2) (2*a) a := by simpa using hasDerivAt_pow 2 a
    exact h.const_add (ell^2)
  have hR : HasDerivAt (fun x : ℝ => Real.sqrt (ell^2+x^2)) (a/Real.sqrt (ell^2+a^2)) a := by
    have h := (Real.hasDerivAt_sqrt hRa.ne').comp a hS
    refine h.congr_deriv ?_
    change (1/(2*Real.sqrt (ell^2+a^2)))*(2*a) = a/Real.sqrt (ell^2+a^2)
    field_simp [(Real.sqrt_pos.mpr hRa).ne']
  have hLin : HasDerivAt (fun x : ℝ => x*b) b a := by
    simpa only [one_mul] using (hasDerivAt_id' a).mul_const b
  have hP := (hR.mul_const (Real.sqrt (ell^2+b^2))).mul_const (Real.cosh (ell*ξ))
  have h := (((hP.add hLin).div_const (ell^2)).sub_const 1).const_mul 2
  exact h.congr_deriv (by ring)

/-- The original opposite-side radial derivative is controlled by the
shifted displacement on any positive physical transition. -/
theorem across_waist_area_radial_derivative_add_bound (ell a b ξ : ℝ)
    (hEll : 0 < ell) (ha : 0 < a) (hb : 0 ≤ b) :
    a * ‖deriv (fun x => acrossWaistAreaDisplacement ell x b ξ) a‖ ≤
      acrossWaistAreaDisplacement ell a b ξ + 2 := by
  let q := Real.sqrt (ell^2+b^2)
  let p := Real.sqrt (ell^2+a^2)
  let C := Real.cosh (ell*ξ)
  let σ := acrossWaistAreaDisplacement ell a b ξ
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hp : 0 < p := Real.sqrt_pos.mpr (by positivity)
  have h := (across_waist_area_displacement_hasDerivAt ell a b ξ hEll).deriv
  change deriv (fun x => acrossWaistAreaDisplacement ell x b ξ) a =
    2*((a/p)*q*C+b)/ell^2 at h
  rw [h,Real.norm_eq_abs,abs_of_nonneg (by dsimp only [C]; positivity)]
  have hP : a*(a/p) ≤ p := by
    have he : p^2 = ell^2+a^2 := Real.sq_sqrt (by positivity)
    rw [show a*(a/p) = a^2/p by ring]
    exact (div_le_iff₀ hp).mpr (by nlinarith only [he,sq_nonneg ell])
  have hPC := mul_le_mul_of_nonneg_right hP (show 0 ≤ q*C by dsimp only [C]; positivity)
  have hL : a*((a/p)*q*C+b) ≤ p*q*C+a*b := calc
    _ = (a*(a/p))*(q*C)+a*b := by ring
    _ ≤ p*(q*C)+a*b := add_le_add hPC le_rfl
    _ = _ := by ring
  have hL' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num : 0 ≤ (2:ℝ)))
    (sq_nonneg ell)
  calc
    _ = (2*(a*((a/p)*q*C+b)))/ell^2 := by ring
    _ ≤ (2*(p*q*C+a*b))/ell^2 := hL'
    _ = _ := by dsimp only [σ,acrossWaistAreaDisplacement]; ring

/-- Near zero the opposite-side displacement itself bounds the true
normal derivative uniformly. -/
theorem across_waist_area_radial_derivative_bound (A ell a b ξ : ℝ)
    (hEll : 0 < ell) (hEllA : 2*ell ≤ A) (ha : A ≤ a) (hb : 0 ≤ b) :
    ‖deriv (fun x => acrossWaistAreaDisplacement ell x b ξ) a‖ ≤
      (2/A) * acrossWaistAreaDisplacement ell a b ξ := by
  have hA : 0 < A := (by positivity : 0 < 2*ell).trans_le hEllA
  have ha₀ := hA.trans_le ha
  let q := Real.sqrt (ell^2+b^2)
  let σ := acrossWaistAreaDisplacement ell a b ξ
  have hqEll : ell ≤ q := (Real.le_sqrt hEll.le (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg b))
  have hLower : 2 ≤ σ := by
    have h := across_waist_area_displacement_inward_lower A ell a b ξ hEll hEllA ha hb
    calc
      _ = (2*ell)*ell*ell⁻¹^2 := by field_simp [hEll.ne']
      _ ≤ a*q*(ell⁻¹^2+ξ^2) := mul_le_mul (mul_le_mul (hEllA.trans ha) hqEll hEll.le ha₀.le)
        (le_add_of_nonneg_right (sq_nonneg ξ)) (sq_nonneg _) (by positivity)
      _ ≤ _ := h
  have hDeriv := across_waist_area_radial_derivative_add_bound ell a b ξ hEll ha₀ hb
  have hP' : ‖deriv (fun x => acrossWaistAreaDisplacement ell x b ξ) a‖ ≤ (2*σ)/a := by
    apply (le_div_iff₀ ha₀).mpr
    rw [mul_comm _ a]
    change a * ‖deriv (fun x => acrossWaistAreaDisplacement ell x b ξ) a‖ ≤ 2*σ
    exact hDeriv.trans (by linarith only [hLower])
  exact hP'.trans ((div_le_div_of_nonneg_left (by linarith only [hLower]) hA ha).trans_eq (by ring))

end WP.V5.Spectral.SchulzeExact
