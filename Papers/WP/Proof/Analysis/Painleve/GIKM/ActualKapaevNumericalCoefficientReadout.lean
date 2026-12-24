import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevOrderedHamiltonian
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualNumericalStokes

/-! The Gaussian coefficient of the actual ordered spectral ratio determines the original constant. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter PainleveGIKMConnection PainleveOrderedJumpActual
open WP.External WP.External.PainleveAnalytic
open scoped Topology

private theorem originalOrderedGaussian_eq_stokes :
    I / (4 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Real.rpow 3 (1 / 4 : ℝ) : ℂ)) =
      ((Real.sqrt 6 : ℂ)⁻¹ * (-S₁)) / 2 := by
  let p := Real.rpow 3 (1 / 4 : ℝ)
  have hp : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hs₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hP : p ^ 2 = Real.sqrt 3 := by
    calc
      p ^ 2 = (3 : ℝ) ^ ((1 / 4 : ℝ) * (2 : ℕ)) :=
        (Real.rpow_mul_natCast (x := 3) (by norm_num) (1 / 4) 2).symm
      _ = Real.sqrt 3 := by rw [Real.sqrt_eq_rpow]; norm_num
  have hSix : Real.sqrt 6 = Real.sqrt 2 * p ^ 2 := by
    rw [hP, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  change I / (4 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) * (p : ℂ)) =
      ((Real.sqrt 6 : ℂ)⁻¹ * (-S₁)) / 2
  rw [hSix, S₁, stokesAmplitude]
  change _ = (((Real.sqrt 2 * p ^ 2 : ℝ) : ℂ)⁻¹ *
      (-(-((p / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * I))) / 2
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs₂.ne', Complex.ofReal_ne_zero.mpr hsπ.ne',
    Complex.ofReal_ne_zero.mpr hp.ne']
  <;> ring

/-- The numeric original Stokes coefficient follows from the actual Gaussian ratio limit. -/
theorem actual_numerical_stokes_of_orderedGaussian
    (h : Tendsto (fun a : ℝ => kapaevOrderedSaddleWeight a *
      ((kapaevOrderedScalarChange a - kapaevOrderedHamiltonianChange a ^ 2) / 2))
      atTop (𝓝 (I / (4 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Real.rpow 3 (1 / 4 : ℝ) : ℂ))))) :
    piStokesMultiplier = -S₁ := by
  have hh := tendsto_nhds_unique tendsto_kapaevOrdered_actual_ratio_coefficient h
  rw [originalOrderedGaussian_eq_stokes] at hh
  have hInv : (Real.sqrt 6 : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne')
  apply mul_left_cancel₀ hInv
  exact (div_left_inj' (by norm_num : (2 : ℂ) ≠ 0)).mp hh

end WP.Analysis.PainleveKapaevSaddleActual
