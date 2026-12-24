import Mathlib

/-!
The final measure-theoretic step of v5 Proposition U.1 (source appO).
This does not prove its new uniform low-energy tail or its transfer to
the actual limiting spectral measures. Those remain internal goals.
-/

noncomputable section

namespace WP.Spectral

open Filter MeasureTheory
open scoped Topology

/-- A square-root upper bound for positive-energy neighborhoods rules out
an atom at zero. No global finiteness or density hypothesis is needed. -/
theorem no_atom_zero_of_sqrt_mass_bound (ν : Measure ℝ) (C t₀ : ℝ)
    (ht₀ : 0 < t₀)
    (hbound : ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ν (Set.Icc 0 t) ≤ ENNReal.ofReal (C * Real.sqrt t)) :
    ν {0} = 0 := by
  have hlimit : Tendsto (fun t : ℝ => ENNReal.ofReal (C * Real.sqrt t))
      (𝓝[>] 0) (𝓝 0) := by
    have hs := (Real.continuous_sqrt.tendsto 0).const_mul C
    simp only [Real.sqrt_zero, mul_zero] at hs
    simpa only [ENNReal.ofReal_zero] using
      (ENNReal.tendsto_ofReal hs).mono_left nhdsWithin_le_nhds
  have hupper : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ν {0} ≤ ENNReal.ofReal (C * Real.sqrt t) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds ht₀).filter_mono nhdsWithin_le_nhds] with t ht ht₀'
    apply le_trans (measure_mono (show ({0} : Set ℝ) ⊆ Set.Icc 0 t from ?_))
      (hbound t ht ht₀'.le)
    intro x hx
    simpa only [Set.mem_singleton_iff.mp hx, Set.mem_Icc, le_refl, true_and] using ht.le
  exact le_antisymm (ge_of_tendsto hlimit hupper) bot_le

end WP.Spectral
