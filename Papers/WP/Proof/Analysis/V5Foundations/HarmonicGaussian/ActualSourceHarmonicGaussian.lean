import Papers.WP.Proof.Analysis.V5Foundations.HarmonicGaussian.ActualHarmonicScaledFirstError
/-! The complete original H18 Gaussian normalization with bounded displacement. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHarmonicGaussianProof
open WP.Analysis Set
theorem harmonic_bounded_displacement_gaussian_proved (B : ℝ) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ h₀ : ℕ, 1 ≤ h₀ ∧ ∀ h ≥ h₀,
      ∀ Y ∈ Icc (0:ℝ) y₀, ∀ m : ℕ, |(m:ℝ)-3*(h:ℝ)/2| ≤ B →
        |WP.harmonicSumMass Y h m /
          (Real.exp (-((m:ℝ)-3*(h:ℝ)/2)^2/(2*(h:ℝ)*harmonicVariance Y)) /
            Real.sqrt (2*Real.pi*h*harmonicVariance Y)) - 1| ≤ C/(h:ℝ) := by
  obtain ⟨c,V,s,hc,hV,hs,hbound⟩ := harmonic_uniform_bounds
  let κ := Real.exp (-B^2/(2*c))/Real.sqrt (2*Real.pi*V)
  have hκ : 0<κ := by dsimp [κ];positivity
  obtain ⟨E,hE,herror⟩ := harmonic_scaled_bounded_first_error B hB
  refine ⟨E/κ,div_pos hE hκ,4,by omega,?_⟩
  intro h hh Y hY m hm
  let d := (m:ℝ)-3*(h:ℝ)/2
  let r := Real.sqrt (h:ℝ)
  let v := harmonicVariance Y
  let g := Real.exp (-(d/r)^2/(2*v))/Real.sqrt (2*Real.pi*v)
  let G := Real.exp (-d^2/(2*(h:ℝ)*v))/Real.sqrt (2*Real.pi*(h:ℝ)*v)
  have hhp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have hr : 0<r := Real.sqrt_pos.mpr hhp
  have hrs : r^2=(h:ℝ) := Real.sq_sqrt hhp.le
  have hr1 : 1≤r := by
    have hhR : (4:ℝ)≤h := by exact_mod_cast hh
    nlinarith
  have hv : 0<v := harmonicVariance_pos Y hY
  have hGp : 0<G := by dsimp [G];positivity
  have hscale := gaussian_mass_scaling v d hv h (by omega)
  change r*G=g at hscale
  have hLow := gaussian_central_lower B c V v d hB hc hV
    (hbound Y hY).2.2.1 (hbound Y hY).2.2.2.1 h (by omega)
    (show |d|≤B*Real.sqrt (h:ℝ) from hm.trans (by change B≤B*r;nlinarith))
  change κ/r≤G at hLow
  have hgLow : κ≤g := by
    rw [← hscale]
    nlinarith [(div_le_iff₀ hr).mp hLow]
  have hgp : 0<g := hκ.trans_le hgLow
  have hErr := herror h hh Y hY m hm
  change |r*harmonicSumMass Y h m-g|≤E/(h:ℝ) at hErr
  have hEq : harmonicSumMass Y h m/G-1=(r*harmonicSumMass Y h m-g)/g := by
    rw [← hscale]
    field_simp
  change |harmonicSumMass Y h m/G-1|≤_
  rw [hEq,abs_div,abs_of_pos hgp]
  calc
    _≤(E/(h:ℝ))/g := div_le_div_of_nonneg_right hErr hgp.le
    _≤(E/(h:ℝ))/κ := div_le_div_of_nonneg_left (by positivity) hκ hgLow
    _=(E/κ)/(h:ℝ) := by ring

end WP.V5.FoundationsHarmonicGaussianProof
