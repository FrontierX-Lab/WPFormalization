import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderOppositeSideDisplacement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderShiftedLatticeTail
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelBound

/-! Opposite-side kernel terms in the actual physical cylinder are
summable, with a positive power of the waist and the separated radial
decay used in the complementary trace. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar

/-- The original distance to one normalized period translate in the
opposite-side Green kernel. The integer shifts have their physical
longitudinal length `ell`. -/
def oppositeSideCylinderKernelTerm (z : ℂ) (ell θ r₁ r₂ : ℝ) (n : ℤ) : ℂ :=
  freeHyperbolicResolventKernel z
    (2 * (Real.cosh (dist (fermiPoint r₁ (ell * θ))
      (fermiPoint r₂ (-(n : ℝ) * ell))) - 1))

/-- The explicit elementary-periodic Green profile decays like
`ell^(2*r-1) * |a|^(-r) * |b|^(-r)` between separated fixed physical
area cuts, locally uniformly in the original spectral parameter. -/
theorem opposite_side_cylinder_green_profile_bound (r R A B : ℝ) (hr : 1 / 2 < r)
    (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (z : ℂ) (ell θ r₁ r₂ : ℝ), r ≤ z.re → z.re ≤ R →
        0 < ell → ell ≤ 1 → θ ∈ Icc 0 1 →
        ell * Real.sinh r₁ ≤ -A → B ≤ ell * Real.sinh r₂ →
        let a := ell * Real.sinh r₁
        let b := ell * Real.sinh r₂
        Summable (fun n : ℤ => ‖oppositeSideCylinderKernelTerm z ell θ r₁ r₂ n‖) ∧
          (∑' n : ℤ, ‖oppositeSideCylinderKernelTerm z ell θ r₁ r₂ n‖) ≤
            C * ell ^ (2 * r - 1) * |a| ^ (-r) * |b| ^ (-r) := by
  obtain ⟨C₀,hC₀,hGreen⟩ := free_hyperbolic_resolvent_kernel_power_bound r R (4 * A * B)
    (by linarith) (by positivity)
  obtain ⟨G,hG,hLattice⟩ := shifted_quadratic_lattice_majorant r hr
  let C := C₀ * G * (2 : ℝ) ^ (1 - 2 * r)
  refine ⟨C, mul_nonneg (mul_nonneg hC₀ hG.le) (Real.rpow_nonneg (by norm_num) _), ?_⟩
  intro z ell θ r₁ r₂ hz hz' hEll hEllSmall hθ hLeft hRight
  let a := ell * Real.sinh r₁
  let b := ell * Real.sinh r₂
  let L := 2 / ell
  have hL : 1 ≤ L := (le_div_iff₀ hEll).mpr (by linarith)
  have ha : a < 0 := hLeft.trans_lt (neg_lt_zero.mpr hA)
  have hb : 0 < b := hB.trans_le hRight
  have haAbs : A ≤ |a| := by rw [abs_of_neg ha]; linarith only [hLeft]
  have hbAbs : B ≤ |b| := by rwa [abs_of_pos hb]
  have hS₁ : Real.sinh r₁ ≤ 0 := by
    exact nonpos_of_mul_nonpos_right ha.le hEll
  have hS₂ : 0 ≤ Real.sinh r₂ := by
    exact nonneg_of_mul_nonneg_right hb.le hEll
  have hSides : Real.sinh r₁ * Real.sinh r₂ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hS₁ hS₂
  let f (n : ℤ) := (L ^ 2 + ((n : ℝ) + θ) ^ 2) ^ (-r)
  let c := C₀ * |a * b| ^ (-r)
  obtain ⟨hF,hFbound⟩ := hLattice L θ hL hθ
  have hF' : Summable (fun n => c * f n) := hF.mul_left c
  have hab : 0 < |a * b| := abs_pos.mpr (mul_ne_zero ha.ne hb.ne')
  have habLow : A * B ≤ |a * b| := by
    rw [abs_mul]
    exact mul_le_mul haAbs hbAbs hB.le (abs_nonneg _)
  have hDom (n : ℤ) : ‖oppositeSideCylinderKernelTerm z ell θ r₁ r₂ n‖ ≤ c * f n := by
    let σ := 2 * (Real.cosh (dist (fermiPoint r₁ (ell * θ))
      (fermiPoint r₂ (-(n : ℝ) * ell))) - 1)
    have hD : |a * b| * (L ^ 2 + ((n : ℝ) + θ) ^ 2) ≤ σ := by
      have h := fermi_opposite_side_displacement_lower ell r₁ r₂ (ell * θ)
        (-(n : ℝ) * ell) hEll hSides
      change |a * b| * (((ell * θ - (-(n : ℝ) * ell)) / ell) ^ 2 + 4 / ell ^ 2) ≤ σ at h
      have hEq : (ell * θ - (-(n : ℝ) * ell)) / ell = (n : ℝ) + θ := by
        field_simp [hEll.ne'] <;> ring
      rw [hEq,show 4 / ell ^ 2 = L ^ 2 by dsimp only [L]; ring] at h
      simpa only [add_comm] using h
    have hD' : 4 * A * B ≤ σ := by
      have hL' : 2 ≤ L := (le_div_iff₀ hEll).mpr (by linarith)
      have hQ : 4 ≤ L ^ 2 + ((n : ℝ) + θ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) + θ)]
      calc
        _ = (A * B) * 4 := by ring
        _ ≤ |a * b| * (L ^ 2 + ((n : ℝ) + θ) ^ 2) :=
          mul_le_mul habLow hQ (by norm_num) hab.le
        _ ≤ _ := hD
    change ‖freeHyperbolicResolventKernel z σ‖ ≤ c * f n
    have hP : 0 < L ^ 2 + ((n : ℝ) + θ) ^ 2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (zero_lt_one.trans_le hL)) (sq_nonneg _)
    calc
      _ ≤ C₀ * σ ^ (-r) := hGreen _ _ hz hz' hD'
      _ ≤ C₀ * (|a * b| * (L ^ 2 + ((n : ℝ) + θ) ^ 2)) ^ (-r) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hab hP) hD
          (by linarith)) hC₀
      _ = _ := by rw [Real.mul_rpow hab.le hP.le]; exact (mul_assoc _ _ _).symm
  have hAbs := hF'.of_nonneg_of_le (fun n => norm_nonneg _) hDom
  refine ⟨hAbs,?_⟩
  have hc : 0 ≤ c := mul_nonneg hC₀ (Real.rpow_nonneg hab.le _)
  have hScale : L ^ (1 - 2 * r) = (2 : ℝ) ^ (1 - 2 * r) * ell ^ (2 * r - 1) := by
    dsimp only [L]
    rw [Real.div_rpow (by norm_num) hEll.le,
      show ell ^ (1 - 2 * r) = (ell ^ (2 * r - 1))⁻¹ by
        rw [← Real.rpow_neg hEll.le]; congr 1; ring,
      div_inv_eq_mul]
  calc
    _ ≤ ∑' n, c * f n := hAbs.tsum_le_tsum hDom hF'
    _ = c * ∑' n, f n := tsum_mul_left
    _ ≤ c * (G * L ^ (1 - 2 * r)) := mul_le_mul_of_nonneg_left hFbound hc
    _ = _ := by rw [hScale]; dsimp only [c,C]; rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]; ring

end WP.V5.Spectral.SchulzeExact
