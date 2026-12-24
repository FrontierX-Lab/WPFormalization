import Papers.WP.Proof.Volumes.SaddleModelNormalization
import Papers.WP.Proof.Volumes.PoissonLeadingDiagonal

noncomputable section
namespace WP.HigherOrder.V5
open Set

lemma extractionQ_gaussian_normalization (g p k : ℕ)
    (hs : Stable g p) (_hp : 1 ≤ p) (hk : 1 ≤ k) :
    let h : ℝ := complexity g p
    let Y := densityY (2*(k:ℝ)/h)
    let x := XR Y
    let σ := Real.sqrt (h*euler Psi x)
    extractionQ g p k/(markedModel g p Y*x⁻¹^k/(Real.pi*σ)) =
      (Real.sqrt (2*Real.pi*k)*poissonCenter k)/Real.sqrt (2*Real.pi) := by
  dsimp only
  let h : ℝ := complexity g p
  let Y : ℝ := densityY (2*(k:ℝ)/h)
  let x : ℝ := XR Y
  let σ : ℝ := Real.sqrt (h*euler Psi x)
  have hh : 0 < h := by
    have hn : 0 < complexity g p := by dsimp [Stable,complexity] at *; omega
    change (0:ℝ) < (complexity g p:ℝ)
    exact_mod_cast hn
  have hkp : (0:ℝ) < k := by exact_mod_cast (show 0<k by omega)
  have hd := Analysis.physicalDensitySaddle_spec ((k:ℝ)/h) (div_pos hkp hh)
  rw [show 2*((k:ℝ)/h)=2*(k:ℝ)/h by ring] at hd
  have hx : x ∈ Ioo (0:ℝ) xCritical := hd.1
  have hroot : (k:ℝ) = h*Psi x := by
    have he := (div_eq_iff hh.ne').mp hd.2.symm
    calc
      (k:ℝ) = Psi x*h := he
      _ = h*Psi x := mul_comm _ _
  have hy : Y = inverseY x := Analysis.densityY_at_positive_saddle g p k x hh hk hx hroot
  have hY : Y ∈ Ico (0:ℝ) y₀ := (Analysis.densityY_spec _ (by positivity : 0 ≤ 2*(k:ℝ)/h)).1
  have hM : markedModel g p Y ≠ 0 := (markedModel_pos_parameter g p hs Y hY).ne'
  have hvar : 0 < euler Psi x := mul_pos hx.1 (Analysis.Psi_deriv_pos_interior x ⟨hx.1.le,hx.2⟩)
  have hσ : σ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hh hvar)).ne'
  have he := Analysis.extractionQ_standardized_normalizer_exact g p k x hh hk hx hroot
  rw [←hy] at he
  change extractionQ g p k*x^k*σ = markedModel g p Y/Real.pi*poissonCenter k*Real.sqrt (k:ℝ) at he
  have hmain : extractionQ g p k/(markedModel g p Y*x⁻¹^k/(Real.pi*σ)) =
      poissonCenter k*Real.sqrt (k:ℝ) := by
    simp only [inv_pow]
    field_simp [hM,hx.1.ne',hσ,Real.pi_ne_zero]
    field_simp [Real.pi_ne_zero] at he
    convert he using 1
    ring
  change extractionQ g p k/(markedModel g p Y*x⁻¹^k/(Real.pi*σ)) = _
  rw [hmain,Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2*Real.pi)]
  field_simp

end WP.HigherOrder.V5
