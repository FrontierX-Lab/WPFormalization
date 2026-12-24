import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentSaddleChange
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentDirectionalCoefficient
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevVariableSaddleCoefficient

/-! The literal leading saddle coefficient in the complete original residual. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter MeasureTheory PainleveKapaevActual
open scoped Topology

/-- The positive segment and the overlap correction cancel in the linear diagonal difference. -/
theorem kapaevFiveComponentResidualDensity_diagonal_coefficient_sub {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (σ τ : ℂ) :
    kapaevFiveComponentCauchyCoefficient a ρ (kapaevFiveComponentResidualDensity h σ 0 0) -
      kapaevFiveComponentCauchyCoefficient a ρ (kapaevFiveComponentResidualDensity h τ 0 0) =
      actualSaddleP1 a (σ - τ) 0 0 := by
  let f := kapaevFiveComponentResidualDensity h σ 0 0
  let g := kapaevFiveComponentResidualDensity h τ 0 0
  let f₀ := kapaevVariableMixedResidualDensity h σ 0 0 0 0
  let g₀ := kapaevVariableMixedResidualDensity h τ 0 0 0 0
  change kapaevFiveComponentCauchyCoefficient a ρ f - kapaevFiveComponentCauchyCoefficient a ρ g = _
  have hp : f.2 = g.2 := rfl
  simp only [kapaevFiveComponentCauchyCoefficient, hp, add_sub_add_right_eq_sub]
  rw [kapaevMixedPhysicalCauchyCoefficient_sub_of_same_turning h (f := f.1) (g := g.1) rfl]
  have h₀ := kapaevVariableMixedResidualDensity_diagonal_coefficient_sub h σ τ 0 0
  change kapaevMixedPhysicalCauchyCoefficient a ρ f₀ - kapaevMixedPhysicalCauchyCoefficient a ρ g₀ =
    _ at h₀
  rw [kapaevMixedPhysicalCauchyCoefficient_sub_of_same_turning h (f := f₀) (g := g₀) rfl] at h₀
  rw [← h₀]
  congr 1
  apply integral_congr_ae
  have hEq : f.1.2 - g.1.2 = f₀.2 - g₀.2 :=
    (kapaevSplitSaddleResidualDensity_sub h.large σ τ 0 0).trans
      (kapaevVariableSaddleResidualDensity_sub h.large σ τ 0 0).symm
  have hSub := Lp.coeFn_sub f.1.2 g.1.2
  rw [hEq] at hSub
  filter_upwards [hSub, Lp.coeFn_sub f₀.2 g₀.2] with q hf hg
  have hDiff : f.1.2 q - g.1.2 q = f₀.2 q - g₀.2 q := hf.symm.trans hg
  exact congrArg ((saddleContourDeriv a q * kapaevSaddleHalfPhase a q) * ·) hDiff

/-- The linear five-piece residual retains the original numerical saddle limit. -/
theorem kapaevFiveComponentResidualDensity_diagonal_leading {ρ : ℝ} (σ τ : ℂ)
    (wa wb : ℝ → KapaevFiveComponentMatrixDensity ρ)
    (hw : ∀ᶠ a : ℝ in atTop, ∃ h : KapaevMixedContourScale a ρ,
      wa a = kapaevFiveComponentResidualDensity h σ ∧ wb a = kapaevFiveComponentResidualDensity h τ) :
    Tendsto (fun a : ℝ => (Real.rpow a (1 / 4 : ℝ) : ℂ) * exp (-2 * kapaevG a a) *
      (kapaevFiveComponentCauchyCoefficient a ρ (wa a 0 0) -
        kapaevFiveComponentCauchyCoefficient a ρ (wb a 0 0))) atTop
      (𝓝 ((σ - τ) / (4 * (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) *
        (Real.rpow 3 (1 / 4 : ℝ) : ℂ)))) := by
  refine (actualSaddleP1_leading (σ - τ)).congr' ?_
  filter_upwards [hw] with a ha
  obtain ⟨h, hwa, hwb⟩ := ha
  rw [hwa, hwb, kapaevFiveComponentResidualDensity_diagonal_coefficient_sub h]

end WP.Analysis.PainleveKapaevSaddleActual
