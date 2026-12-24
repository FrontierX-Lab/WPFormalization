import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SameSideGreenNormalKernel
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderShiftedLatticeTail

/-! The original inward same-side Green and normal rows obey the parabolic
square-integrable bound uniformly over the narrowing positive cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set

namespace WP.V5.Spectral.SchulzeExact

/-- Replacing the vanishing waist by its physical parabolic limit
preserves one radial envelope for both original same-side rows. -/
theorem inward_same_side_green_and_normal_rows_envelope (r R A M : ℝ)
    (hr : 1/2 < r) (hr₁ : r < 1) (hA : 0 < A) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (z : ℂ) (ell a b θ : ℝ), r ≤ z.re → z.re ≤ R → ‖z‖ ≤ M →
      0 ≤ ell → ell ≤ A → A ≤ a → 0 < b → b ≤ A/2 → Real.sqrt (ell^2+b^2) ≤ 1 →
      θ ∈ Icc (0 : ℝ) 1 →
      let K (n : ℤ) := freeHyperbolicResolventKernel z (sameSideCylinderDisplacement ell a b ((n : ℝ)+θ))
      let D (n : ℤ) := sameSideCylinderNormalTerm z ell a b ((n : ℝ)+θ)
      Summable (fun n => ‖K n‖) ∧ Summable (fun n => ‖D n‖) ∧
        (∑' n, ‖K n‖) + (∑' n, ‖D n‖) ≤ C*b^(r-1) := by
  let P := A/8
  have hP : 0 < P := by dsimp only [P]; positivity
  obtain ⟨B,hB,hKernel⟩ := free_hyperbolic_resolvent_kernel_power_bound r R P (by linarith) hP
  obtain ⟨G,hG,hLattice⟩ := shifted_quadratic_lattice_majorant r hr
  let C := (1+(5/A)*M)*B*P^(-r)*G
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro z ell a b θ hz hz' hzM hEll hEllA ha hb hbA hq₁ hθ
  dsimp only
  let q := Real.sqrt (ell^2+b^2)
  let L := q⁻¹
  let σ (n : ℤ) := sameSideCylinderDisplacement ell a b ((n : ℝ)+θ)
  let K (n : ℤ) := freeHyperbolicResolventKernel z (σ n)
  let D (n : ℤ) := sameSideCylinderNormalTerm z ell a b ((n : ℝ)+θ)
  let W (n : ℤ) := (L^2+((n : ℝ)+θ)^2)^(-r)
  let H := B*(P*q)^(-r)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hqb : b ≤ q := (Real.le_sqrt hb.le (by positivity)).mpr
    (le_add_of_nonneg_left (sq_nonneg ell))
  have hL : 1 ≤ L := (one_le_inv₀ hq).mpr hq₁
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hPL : P ≤ P*q*L^2 := by
    have hqL : q*L = 1 := mul_inv_cancel₀ hq.ne'
    calc
      _ ≤ P*L := le_mul_of_one_le_right hP.le hL
      _ = P*(q*L)*L := by rw [hqL,mul_one]
      _ = _ := by ring
  have hDisp (n : ℤ) : P*q*(L^2+((n : ℝ)+θ)^2) ≤ σ n :=
    sameSideCylinderDisplacement_inward_lower A ell a b _ hA hEll hEllA ha hb hbA
  have hFloor (n : ℤ) : P ≤ σ n := hPL.trans ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)).trans (hDisp n))
  have hNorm (w : ℂ) (hw : r ≤ w.re) (hw' : w.re ≤ R) (n : ℤ) :
      ‖freeHyperbolicResolventKernel w (σ n)‖ ≤ H*W n := by
    refine (hKernel w _ hw hw' (hFloor n)).trans ?_
    have hσ : 0 < P*q*(L^2+((n : ℝ)+θ)^2) := by positivity
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hσ (hDisp n) (by linarith)) hB).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity)]
    dsimp only [H,W]
    ring
  have hNormD (n : ℤ) : ‖D n‖ ≤ ((5/A)*M*H)*W n := by
    have hDA := same_side_inward_displacement_radial_derivative_bound A a b ell ((n : ℝ)+θ) hA ha hb hbA
    have hσ : 0 < σ n := hP.trans_le (hFloor n)
    have hDG := free_radial_green_derivative_le_real_kernel z (by linarith) (σ n) hσ
    have hK := hNorm (z.re : ℂ) (by simpa only [Complex.ofReal_re])
      (by simpa only [Complex.ofReal_re]) n
    dsimp only [D,sameSideCylinderNormalTerm]
    rw [norm_mul,Complex.norm_real]
    calc
      _ ≤ ((5/A)*σ n)*((‖z‖/σ n)*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ n)‖) :=
        mul_le_mul hDA hDG (norm_nonneg _) (by positivity)
      _ = (5/A)*‖z‖*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ n)‖ :=
        by field_simp [hA.ne',hσ.ne']
      _ ≤ (5/A)*M*(H*W n) := mul_le_mul (mul_le_mul_of_nonneg_left hzM (by positivity))
        hK (norm_nonneg _) (by positivity)
      _ = _ := by ring
  obtain ⟨hS,hSum⟩ := hLattice L θ hL hθ
  have hKS : Summable (fun n => ‖K n‖) := (hS.mul_left H).of_nonneg_of_le (fun _ => norm_nonneg _)
    (hNorm z hz hz')
  have hDS : Summable (fun n => ‖D n‖) := (hS.mul_left ((5/A)*M*H)).of_nonneg_of_le
    (fun _ => norm_nonneg _) hNormD
  refine ⟨hKS,hDS,?_⟩
  have hKa := hKS.tsum_le_tsum (hNorm z hz hz') (hS.mul_left H)
  have hDa := hDS.tsum_le_tsum hNormD (hS.mul_left ((5/A)*M*H))
  rw [tsum_mul_left] at hKa hDa
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hScale : L^(1-2*r) = q^(2*r-1) := by
    dsimp only [L]
    rw [Real.inv_rpow hq.le,← Real.rpow_neg hq.le]
    congr 1
    ring
  calc
    _ ≤ H*(∑' n, W n) + ((5/A)*M*H)*(∑' n, W n) := add_le_add hKa hDa
    _ = (1+(5/A)*M)*H*(∑' n, W n) := by ring
    _ ≤ (1+(5/A)*M)*H*(G*L^(1-2*r)) := mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = C*q^(r-1) := by
      rw [hScale]
      dsimp only [C,H]
      rw [Real.mul_rpow hP.le hq.le]
      calc
        _ = (1+(5/A)*M)*B*P^(-r)*G*(q^(-r)*q^(2*r-1)) := by ring
        _ = _ := by rw [← Real.rpow_add hq,show -r+(2*r-1)=r-1 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hb hqb (by linarith)) (by positivity)

end WP.V5.Spectral.SchulzeExact
