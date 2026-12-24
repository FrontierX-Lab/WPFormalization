import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderAcrossWaistAreaDisplacement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderShiftedLatticeTail
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelRadialDerivative
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The complete cross-waist Green row and its compact normal derivative
have one square-integrable envelope through the vanishing cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The exact normal term in the fixed radial coordinate on opposite
sides of the genuine geometric waist. -/
def acrossWaistNormalGreenTerm (z : ℂ) (ell a b ξ : ℝ) : ℂ :=
  ((deriv (fun x => acrossWaistAreaDisplacement ell x b ξ) a : ℝ) : ℂ) *
    deriv (freeHyperbolicResolventKernel z) (acrossWaistAreaDisplacement ell a b ξ)

/-- Both the original scalar and first normal rows retain the shrinking
waist factor on the full opposite ray, including points near the axis. -/
theorem across_waist_green_and_normal_rows_envelope (r R A M : ℝ)
    (hr : 1/2 < r) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (z : ℂ) (ell a b θ : ℝ), r ≤ z.re → z.re ≤ R → ‖z‖ ≤ M →
      0 < ell → ell ≤ 1 → 2*ell ≤ A → A ≤ a → 0 ≤ b → θ ∈ Icc (0 : ℝ) 1 →
      let q := Real.sqrt (ell^2+b^2)
      let K (n : ℤ) := freeHyperbolicResolventKernel z (acrossWaistAreaDisplacement ell a b ((n : ℝ)+θ))
      let D (n : ℤ) := acrossWaistNormalGreenTerm z ell a b ((n : ℝ)+θ)
      Summable (fun n => ‖K n‖) ∧ Summable (fun n => ‖D n‖) ∧
        (∑' n, ‖K n‖) + (∑' n, ‖D n‖) ≤ C*ell^(2*r-1)*q^(-r) := by
  obtain ⟨B,hB,hKernel⟩ := free_hyperbolic_resolvent_kernel_power_bound r R A (by linarith) hA
  obtain ⟨G,hG,hLattice⟩ := shifted_quadratic_lattice_majorant r hr
  let C := (1+(2/A)*M)*B*A^(-r)*G
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro z ell a b θ hz hz' hzM hEll hEll₁ hEllA ha hb hθ
  dsimp only
  let q := Real.sqrt (ell^2+b^2)
  let L := ell⁻¹
  let σ (n : ℤ) := acrossWaistAreaDisplacement ell a b ((n : ℝ)+θ)
  let K (n : ℤ) := freeHyperbolicResolventKernel z (σ n)
  let D (n : ℤ) := acrossWaistNormalGreenTerm z ell a b ((n : ℝ)+θ)
  let W (n : ℤ) := (L^2+((n : ℝ)+θ)^2)^(-r)
  let H := B*(a*q)^(-r)
  have ha₀ := hA.trans_le ha
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqEll : ell ≤ q := (Real.le_sqrt hEll.le (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg b))
  have hL : 1 ≤ L := (one_le_inv₀ hEll).mpr hEll₁
  have hHL : A ≤ a*q*L^2 := by
    have hEllInv : ell * L = 1 := mul_inv_cancel₀ hEll.ne'
    have h := mul_le_mul (mul_le_mul ha hqEll hEll.le ha₀.le) (le_refl (L^2)) (sq_nonneg _) (by positivity)
    have hE : A*ell*L^2 = A*L := by
      calc
        _ = A*(ell*L)*L := by ring
        _ = _ := by rw [hEllInv,mul_one]
    rw [hE] at h
    exact (le_mul_of_one_le_right hA.le hL).trans h
  have hD (n : ℤ) : a*q*(L^2+((n : ℝ)+θ)^2) ≤ σ n :=
    across_waist_area_displacement_inward_lower A ell a b _ hEll hEllA ha hb
  have hFloor (n : ℤ) : A ≤ σ n := hHL.trans ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)).trans (hD n))
  have hNorm (w : ℂ) (hw : r ≤ w.re) (hw' : w.re ≤ R) (n : ℤ) :
      ‖freeHyperbolicResolventKernel w (σ n)‖ ≤ H*W n := by
    refine (hKernel w _ hw hw' (hFloor n)).trans ?_
    have hσ : 0 < a*q*(L^2+((n : ℝ)+θ)^2) := by
      have hL₀ : 0 < L := zero_lt_one.trans_le hL
      positivity
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hσ (hD n) (by linarith)) hB).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    dsimp only [H,W]
    ring
  have hNormD (n : ℤ) : ‖D n‖ ≤ ((2/A)*M*H)*W n := by
    have hDA := across_waist_area_radial_derivative_bound A ell a b ((n : ℝ)+θ) hEll hEllA ha hb
    have hσ : 0 < σ n := hA.trans_le (hFloor n)
    have hDG := free_radial_green_derivative_le_real_kernel z (by linarith) (σ n) hσ
    have hK := hNorm (z.re : ℂ) (by simpa only [Complex.ofReal_re])
      (by simpa only [Complex.ofReal_re]) n
    dsimp only [D,acrossWaistNormalGreenTerm]
    rw [norm_mul,Complex.norm_real]
    calc
      _ ≤ ((2/A)*σ n)*((‖z‖/σ n)*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ n)‖) :=
        mul_le_mul hDA hDG (norm_nonneg _) (by positivity)
      _ = (2/A)*‖z‖*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ n)‖ :=
        by field_simp [hA.ne',hσ.ne']
      _ ≤ (2/A)*M*(H*W n) := mul_le_mul (mul_le_mul_of_nonneg_left hzM (by positivity))
        hK (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨hS,hSum⟩ := hLattice L θ hL hθ
  have hKS : Summable (fun n => ‖K n‖) := (hS.mul_left H).of_nonneg_of_le
    (fun _ => norm_nonneg _) (hNorm z hz hz')
  have hDS : Summable (fun n => ‖D n‖) := (hS.mul_left ((2/A)*M*H)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hNormD
  refine ⟨hKS,hDS,?_⟩
  have hKa := hKS.tsum_le_tsum (hNorm z hz hz') (hS.mul_left H)
  have hDa := hDS.tsum_le_tsum hNormD (hS.mul_left ((2/A)*M*H))
  rw [tsum_mul_left] at hKa hDa
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hHA : H ≤ B*A^(-r)*q^(-r) := by
    dsimp only [H]
    rw [Real.mul_rpow ha₀.le hq.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hA ha (by linarith)) hB) (by positivity)
  have hScale : L^(1-2*r) = ell^(2*r-1) := by
    dsimp only [L]
    rw [Real.inv_rpow hEll.le,← Real.rpow_neg hEll.le]
    congr 1
    ring
  calc
    _ ≤ H*(∑' n, W n) + ((2/A)*M*H)*(∑' n, W n) := add_le_add hKa hDa
    _ = (1+(2/A)*M)*H*(∑' n, W n) := by ring
    _ ≤ (1+(2/A)*M)*H*(G*L^(1-2*r)) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ ≤ (1+(2/A)*M)*(B*A^(-r)*q^(-r))*(G*L^(1-2*r)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHA (by positivity)) (by positivity)
    _ = _ := by rw [hScale]; dsimp only [C]; ring

/-- The full cross-waist physical radial factor is bounded both by the
integrable near-axis power and the integrable far power. -/
theorem across_waist_envelope_bound (r ell b : ℝ) (hr : 1/2 < r) (hr₁ : r < 1)
    (hEll : 0 < ell) (hEll₁ : ell ≤ 1) (hb : 0 < b) :
    let q := Real.sqrt (ell^2+b^2)
    ell^(2*r-1)*q^(-r) ≤ b^(r-1) ∧ ell^(2*r-1)*q^(-r) ≤ b^(-r) := by
  dsimp only
  let q := Real.sqrt (ell^2+b^2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqb : b ≤ q := (Real.le_sqrt hb.le (by positivity)).mpr
    (le_add_of_nonneg_left (sq_nonneg ell))
  have hqe : ell ≤ q := (Real.le_sqrt hEll.le (by positivity)).mpr
    (le_add_of_nonneg_right (sq_nonneg b))
  have hR : 0 ≤ 2*r-1 := by linarith
  have hb' := Real.rpow_le_rpow_of_nonpos hb hqb (by linarith : -r ≤ 0)
  refine ⟨?_,?_⟩
  · rcases le_or_gt ell b with h | h
    · calc
        _ ≤ b^(2*r-1)*b^(-r) := mul_le_mul (Real.rpow_le_rpow hEll.le h hR) hb'
          (by positivity) (by positivity)
        _ = _ := by rw [← Real.rpow_add hb,show 2*r-1 + -r = r-1 by ring]
    · have he := Real.rpow_le_rpow_of_nonpos hEll hqe (by linarith : -r ≤ 0)
      calc
        _ ≤ ell^(2*r-1)*ell^(-r) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = ell^(r-1) := by rw [← Real.rpow_add hEll,show 2*r-1 + -r = r-1 by ring]
        _ ≤ _ := Real.rpow_le_rpow_of_nonpos hb h.le (by linarith)
  · calc
      _ ≤ (1 : ℝ) * b^(-r) := mul_le_mul
        (by simpa only [Real.one_rpow] using Real.rpow_le_rpow hEll.le hEll₁ hR) hb'
        (by positivity) zero_le_one
      _ = _ := one_mul _

end WP.V5.Spectral.SchulzeExact
