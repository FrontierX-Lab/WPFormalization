import Papers.WP.Proof.Weighted.ModelValidity
/-! Literal Gamma/coefficient separating mass for the original harmonic
models. The factor theta/6 follows from the exact complexity +1 relation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.FoundationsHandleProof
open Set

theorem separating_model_mass_exact_proved (g g₁ g₂ : ℕ) (d d₁ d₂ : List ℕ)
    (hg : g₁+g₂=g) (_hs : Stable g d.length)
    (_hs₁ : Stable g₁ d₁.length) (_hs₂ : Stable g₂ d₂.length)
    (hh : complexity g₁ d₁.length+complexity g₂ d₂.length+1=complexity g d.length)
    (_hd : d.sum ≤ dimension g d.length) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) (l : ℕ) :
    theta Y l/2*(model g₁ d₁ Y*model g₂ d₂ Y/model g d Y) =
      theta Y l/6 *
      (Real.Gamma (complexity g₁ d₁.length)*Real.Gamma (complexity g₂ d₂.length)/
        Real.Gamma (complexity g d.length)) *
      (harmonicCoeff Y (complexity g₁ d₁.length) (deficit g₁ d₁)*
        harmonicCoeff Y (complexity g₂ d₂.length) (deficit g₂ d₂)/
          harmonicCoeff Y (complexity g d.length) (deficit g d)) := by
  have hp : 0 < complexity g d.length := by unfold complexity Stable at *;omega
  have hG : Real.Gamma (complexity g d.length:ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by exact_mod_cast hp)).ne'
  have hA : harmonicCoeff Y (complexity g d.length) (deficit g d) ≠ 0 :=
    (harmonicCoeff_pos Y _ _ hp hY).ne'
  have h3 : (3:ℝ)^(complexity g d.length) =
      3^(complexity g₁ d₁.length)*3^(complexity g₂ d₂.length)*3 := by
    rw [←hh,pow_succ,pow_add]
  have h4 : (4:ℝ)^g = 4^g₁*4^g₂ := by rw [←hg,pow_add]
  unfold model
  rw [h3,h4]
  field_simp [hG,hA]
  ring

end WP.V5.FoundationsHandleProof
