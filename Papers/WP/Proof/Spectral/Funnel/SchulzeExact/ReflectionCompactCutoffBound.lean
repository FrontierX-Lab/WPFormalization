import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.Positivity

/-! The retained capped reflection cell stays in one compact physical
rectangle as the third reflecting geodesic pinches. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- The usual two cusp height cutoffs and the third-generator cutoff
bound the height below uniformly across the original reflected cell.
The `u` parameter is the square of its positive waist-axis radius. -/
theorem reflected_cell_cutoff_uniform_height (r Y Q A : ℝ)
    (hr : 0 < r) (hY : 0 < Y) (hQ : 0 < Q) (hA : 0 < A) :
    ∃ ε > (0 : ℝ), ∀ (R : ℝ) (z : ℍ), r ≤ R → R ≤ 1/2 →
      0 ≤ z.re → z.re ≤ 1 → z.im ≤ Y → z.re * (2*R-z.re) ≤ z.im^2 →
      z.im ≤ Q*(z.re^2+z.im^2) → 1-2*R ≤ (1-z.re)^2+z.im^2 →
      A ≤ ‖((z : ℂ)-1)^2 - ((1-2*R : ℝ) : ℂ)‖ / (R*z.im) → ε ≤ z.im := by
  let M := 1 + Y^2/r^2
  let L := (1 + 1/r)/r
  have hM : 0 < M := by dsimp only [M]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  let d₀ := (Q*M)⁻¹
  let d₁ := A*r/(2*(L+1))
  refine ⟨min d₀ d₁,lt_min (by dsimp only [d₀]; positivity) (by dsimp only [d₁]; positivity),?_⟩
  intro R z hR hRh hx hx₁ hy hCell hCusp hCore hWaist
  let x := z.re
  let y := z.im
  let t := 1-x
  let u := 1-2*R
  have hY₀ : 0 < y := z.im_pos
  have hR₀ : 0 < R := hr.trans_le hR
  change x * (2*R-x) ≤ y^2 at hCell
  change y ≤ Q*(x^2+y^2) at hCusp
  change u ≤ t^2+y^2 at hCore
  change A ≤ ‖((z : ℂ)-1)^2 - (u : ℂ)‖ / (R*y) at hWaist
  by_cases hZR : x ≤ R
  · have hX : x ≤ y^2/r := (le_div_iff₀ hr).mpr <|
      (mul_le_mul_of_nonneg_left (show r ≤ 2*R-x by linarith) hx).trans hCell
    have hXsq : x^2 ≤ (y^2/r)^2 := pow_le_pow_left₀ hx hX 2
    have hPy : y^2 ≤ Y^2 := pow_le_pow_left₀ hY₀.le hy 2
    have hP : x^2+y^2 ≤ M*y^2 := by
      have h := mul_le_mul_of_nonneg_right hPy (show 0 ≤ y^2/r^2 by positivity)
      dsimp only [M]
      rw [div_pow] at hXsq
      have hEq : y^2 * (y^2/r^2) = (y^2)^2/r^2 := by ring
      rw [hEq] at h
      calc
        _ ≤ Y^2*(y^2/r^2)+y^2 := add_le_add (hXsq.trans h) le_rfl
        _ = _ := by ring
    have hYsq : y ≤ (Q*M)*y^2 := hCusp.trans <| by
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hP hQ.le)
    have hD : d₀ ≤ y := by
      apply (inv_le_iff_one_le_mul₀ (mul_pos hQ hM)).mpr
      have hTriple : y * 1 ≤ y * ((Q*M)*y) := by nlinarith only [hYsq]
      exact (mul_le_mul_iff_right₀ hY₀).mp (by simpa only [mul_comm,mul_left_comm] using hTriple)
    exact (min_le_left _ _).trans hD
  · have ht₀ : 0 ≤ t := sub_nonneg.mpr hx₁
    have ht₁ : t ≤ 1 := sub_le_self _ hx
    have hXR : r ≤ x := hR.trans (le_of_not_ge hZR)
    have hDiv : x*(y^2/r) ≥ y^2 := by
      have h := mul_le_mul_of_nonneg_right hXR (show 0 ≤ y^2/r by positivity)
      rw [show r*(y^2/r) = y^2 by field_simp [hr.ne']] at h
      exact h
    have htB : t-u ≤ y^2/r := by
      apply (mul_le_mul_iff_right₀ (hr.trans_le hXR)).mp
      calc
        _ = x*(2*R-x) := by dsimp only [t,u]; ring
        _ ≤ y^2 := hCell
        _ ≤ _ := by simpa only [mul_comm] using hDiv
    have htX : t*x ≤ (1+1/r)*y^2 := by
      have hTx : t*x = t-t^2 := by dsimp only [t]; ring
      rw [hTx]
      linarith only [htB,hCore,show (1+1/r)*y^2 = y^2+y^2/r by ring]
    have htL : t ≤ L*y^2 := by
      rw [show L*y^2 = ((1+1/r)*y^2)/r by dsimp only [L]; ring]
      exact (le_div_iff₀ hr).mpr ((mul_le_mul_of_nonneg_left hXR ht₀).trans htX)
    have hTSq : t^2 ≤ t := by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht₁)]
    have hD : t^2+y^2 ≤ (L+1)*y^2 := by linarith only [hTSq,htL]
    have hu : 0 ≤ u := by dsimp only [u]; linarith
    have hNorm : ‖((z : ℂ)-1)^2 - (u : ℂ)‖ ≤ 2*(L+1)*y^2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow,Complex.sq_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
      have hSq : Complex.normSq ((z : ℂ)-1) = t^2+y^2 := by
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im,sub_zero,
          UpperHalfPlane.coe_re,UpperHalfPlane.coe_im]
        dsimp only [t,y,x]
        ring
      rw [hSq]
      have hU := hCore.trans hD
      linarith
    have hAprod : A*(R*y) ≤ 2*(L+1)*y^2 :=
      ((le_div_iff₀ (mul_pos hR₀ hY₀)).mp hWaist).trans hNorm
    have hAr : A*(r*y) ≤ A*(R*y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR hY₀.le) hA.le
    have hD' : d₁ ≤ y := by
      apply (div_le_iff₀ (by positivity : 0 < 2*(L+1))).mpr
      apply (mul_le_mul_iff_right₀ hY₀).mp
      simpa only [mul_assoc,mul_left_comm,mul_comm,pow_two] using hAr.trans hAprod
    exact (min_le_right _ _).trans hD'

end WP.V5.Spectral.SchulzeExact
