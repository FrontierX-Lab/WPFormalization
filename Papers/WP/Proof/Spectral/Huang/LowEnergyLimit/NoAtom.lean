import Papers.WP.Proof.Spectral.Huang.LowEnergyLimit.Expected

/-! The final low-energy measure argument, with the upstream actual counting
estimate explicit. This file does not supply that missing geometric estimate. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.LowTailTransfer
open WP WP.External WP.V5.Task2.CriticalMoving
open MeasureTheory Set Filter CuspDominated
open scoped _root_.Topology CompactlySupported
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : HuangCarrierGeometry G H}
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)
include RH

/-- Any SAME physical cusp L1 measure inherits absence of a zero atom from
actual positive-count means uniform down to zero. No finite-surface absence
of zero alone is used to infer this limit statement. -/
theorem cusp_no_zero_atom_of_actual_count_means
    (gs ns : ℕ → ℕ)
    (hn : ∀ᶠ i in atTop, 0 < (ns i : ℝ))
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (nu : Measure ActualOperator.LowEnergy) (hLaw : CuspPhysicalLimitAt S gs ns nu)
    (C t0 : ℝ) (ht0 : 0 < t0)
    (hcount : ∀ r : ℝ, 0 < r → r ≤ t0 → r < 1 / 4 → ∀ᶠ i in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        (huangPositiveCount S X r : ℝ)) (wpProbability G (gs i) (ns i)) ∧
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        (huangPositiveCount S X r : ℝ) ∂wpProbability G (gs i) (ns i)) ≤
          C * (ns i : ℝ) * Real.sqrt r) :
    nu {e | e.val = 0} = 0 := by
  let : IsLocallyFiniteMeasure nu := hLaw.2.1
  apply no_zero_atom_of_cutoff_sqrt_bounds nu C t0 ht0
  intro r hr hrt hr4 F hF hzero
  exact cutoff_integral_le_of_actual_count_mean S RH gs ns (fun i => (ns i:ℝ)) hn
    hprob nu r C hr4 F (fun e => by rw [abs_of_nonneg (hF e).1];exact (hF e).2)
    hzero (hLaw.2.2 F).1 (hLaw.2.2 F).2 (hcount r hr hrt hr4)

/-- The same estimate controls CLOSED physical prefixes, including zero.
The harmless factor sqrt2 comes from a cutoff supported below2s. -/
theorem cusp_closed_prefix_of_actual_count_means
    (gs ns : ℕ → ℕ)
    (hn : ∀ᶠ i in atTop, 0 < (ns i : ℝ))
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (nu : Measure ActualOperator.LowEnergy) (hLaw : CuspPhysicalLimitAt S gs ns nu)
    (C s : ℝ) (hs : 0 < s) (hs4 : 2 * s < 1 / 4)
    (hcount : ∀ᶠ i in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        (huangPositiveCount S X (2 * s) : ℝ)) (wpProbability G (gs i) (ns i)) ∧
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        (huangPositiveCount S X (2 * s) : ℝ) ∂wpProbability G (gs i) (ns i)) ≤
          C * (ns i : ℝ) * Real.sqrt (2 * s)) :
    nu {e | e.val ≤ s} ≤ ENNReal.ofReal (C * Real.sqrt (2 * s)) := by
  let : IsLocallyFiniteMeasure nu := hLaw.2.1
  obtain ⟨F, hF, hone, hzero⟩ := physical_prefix_cutoff s (2 * s) (by linarith) hs4
  have hi := cutoff_integral_le_of_actual_count_mean S RH gs ns (fun i => (ns i:ℝ)) hn
    hprob nu (2 * s) C hs4 F (fun e => by rw [abs_of_nonneg (hF e).1];exact (hF e).2)
    hzero (hLaw.2.2 F).1 (hLaw.2.2 F).2 hcount
  exact (prefix_mass_le_cutoff_integral nu s F (fun e => (hF e).1) hone).trans
    (ENNReal.ofReal_le_ofReal hi)

end WP.V5.Spectral.LowTailTransfer
