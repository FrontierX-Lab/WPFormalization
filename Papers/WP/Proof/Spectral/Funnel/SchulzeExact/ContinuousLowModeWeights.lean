import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ClampedReducedResolvent

/-! Common continuous weights for localized actual low-mode coefficients.
At the convenient anchor −1, the two regularizing inverses multiply the
low-mode indicator by the square of the shifted spectral variable. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

abbrev LowEnergyInterval := Set.Ico (0 : ℝ) (1 / 4)

/-- The original smooth cutoff with any bounded shifted moment. -/
def lowModeTest (n : ℕ) (a : LowEnergyInterval) : C(InverseSpectrumInterval, ℝ) :=
  ⟨fun x => x.val ^ n * lowInverseCutoff a.val x.val,
    (continuous_subtype_val.pow n).mul (Real.smoothTransition.continuous.comp
      ((continuous_subtype_val.sub continuous_const).div_const _))⟩

/-- The exact cutoff may move with the original low eigenvalue. The exponent
also permits the two fixed shifted inverses of a trace-class localization. -/
theorem lowModeTest_continuous (n : ℕ) : Continuous (lowModeTest n) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let T := LowEnergyInterval × InverseSpectrumInterval
  have hE : Continuous (fun p : T => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hX : Continuous (fun p : T => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hD : Continuous (fun p : T => (p.1.val + 1)⁻¹ - 4 / 5) :=
    ((hE.add continuous_const).inv₀ (fun p =>
      (add_pos_of_nonneg_of_pos p.1.property.1 zero_lt_one).ne')).sub continuous_const
  have hV (p : T) : (p.1.val + 1)⁻¹ - 4 / 5 ≠ 0 :=
    sub_ne_zero.mpr (inverse_quarter_lt_small _ p.1.property.1 p.1.property.2).ne'
  exact (hX.pow n).mul (Real.smoothTransition.continuous.comp
    ((hX.sub continuous_const).div hD hV))

/-- For a fixed family of continuous calculus matrix functionals, the
original moving low-energy CFC weights have continuous scalar readouts. -/
theorem continuous_lowModeTest_matrix {T : Type*} [TopologicalSpace T]
    (L : T → C(InverseSpectrumInterval, ℝ) →L[ℝ] ℂ)
    (hL : Continuous fun p : T × C(InverseSpectrumInterval, ℝ) => L p.1 p.2)
    (energy : T → LowEnergyInterval) (hEnergy : Continuous energy) (n : ℕ) :
    Continuous fun t => L t (lowModeTest n (energy t)) :=
  hL.comp (continuous_id.prodMk ((lowModeTest_continuous n).comp hEnergy))

end WP.V5.Spectral.SchulzeExact
