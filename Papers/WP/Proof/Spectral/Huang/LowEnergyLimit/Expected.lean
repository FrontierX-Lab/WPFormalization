import Papers.WP.Proof.Spectral.Huang.LowEnergyLimit.Cutoff
import Papers.WP.Proof.Spectral.Huang.CuspDominatedSpectral.Physical

/-! Exact cutoff transport from an actual spectral count expectation.
The expected-count premise remains visible until Steps1--3 supply it. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.Spectral.LowTailTransfer
open WP WP.External WP.V5.Task2.CriticalMoving
open MeasureTheory Set Filter PhysicalEnergy PositiveDensityLimit
open scoped _root_.Topology CompactlySupported
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : HuangCarrierGeometry G H}
  (S : SpectralGeometry H) (RH : HuangSpectralRealization G H A S)

include RH

/-- All multiplicities of the original positive catalogue occur once. Compact
cutoff makes the infinite statistic a genuine finite sum, not a totalized zero. -/
theorem source_cutoff_abs_le_count {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (r : ℝ) (hr : r < 1 / 4) (F : ActualOperator.LowEnergy → ℝ)
    (hF : ∀ e, |F e| ≤ 1) (hzero : ∀ e, r ≤ e.val → F e = 0) :
    |sourceEnergyStatistic S X F| ≤ (huangPositiveCount S X r : ℝ) := by
  classical
  let hfin := RH.finite_below g n X r hr
  have heq : sourceEnergyStatistic S X F =
      ∑ j ∈ hfin.toFinset, sourceEnergyTerm S X F j := by
    apply tsum_eq_sum
    intro j hj
    have hout : j ∉ {j : ℕ | ∃ ell : ℝ,
        S.positiveEigenvalue X j = some ell ∧ ell ≤ r} := by
      simpa only [Set.Finite.mem_toFinset] using hj
    unfold sourceEnergyTerm
    cases he : S.positiveEigenvalue X j with
    | none => rfl
    | some ell =>
      change (if h : 0<ell ∧ ell<1 / 4 then F ⟨ell, h.1.le, h.2⟩ else 0)=0
      split_ifs with h
      · exact hzero _ (lt_of_not_ge (fun ht => hout ⟨ell, he, ht⟩)).le
      · rfl
  rw [heq]
  calc
    _ ≤ ∑ j ∈ hfin.toFinset, |sourceEnergyTerm S X F j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ hfin.toFinset, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      unfold sourceEnergyTerm
      cases S.positiveEigenvalue X j with
      | none => norm_num
      | some ell =>
        change |if h : 0<ell ∧ ell<1 / 4 then F ⟨ell, h.1.le, h.2⟩ else 0| ≤ 1
        split_ifs with h
        · exact hF _
        · norm_num
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, huangPositiveCount,
        Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]

/-- The limit integral inherits the SAME count mean bound. Normalization is
arbitrary positive scale, so this covers genus and cusp normalization without
changing the measure or assuming an endpoint atom absent. -/
theorem cutoff_integral_le_of_actual_count_mean
    (gs ns : ℕ → ℕ) (scale : ℕ → ℝ)
    (hscale : ∀ᶠ i in atTop, 0 < scale i)
    (hprob : ∀ᶠ i in atTop, IsProbabilityMeasure (wpProbability G (gs i) (ns i)))
    (nu : Measure ActualOperator.LowEnergy) (r C : ℝ) (hr : r < 1 / 4)
    (F : C_c(ActualOperator.LowEnergy, ℝ)) (hF : ∀ e, |F e| ≤ 1)
    (hzero : ∀ e, r ≤ e.val → F e = 0)
    (hstat : ∀ᶠ i in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        sourceEnergyStatistic S X F / scale i) (wpProbability G (gs i) (ns i)))
    (hL1 : Tendsto (fun i => ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |sourceEnergyStatistic S X F / scale i - (∫ e, F e ∂nu)|
      ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0))
    (hcount : ∀ᶠ i in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        (huangPositiveCount S X r : ℝ)) (wpProbability G (gs i) (ns i)) ∧
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        (huangPositiveCount S X r : ℝ) ∂wpProbability G (gs i) (ns i)) ≤
          C * scale i * Real.sqrt r) :
    (∫ e, F e ∂nu) ≤ C * Real.sqrt r := by
  have hlim := expectation_tendsto_of_L1 (fun i => wpProbability G (gs i) (ns i))
    (fun i X => sourceEnergyStatistic S X F / scale i) hprob hstat (∫ e, F e ∂nu) hL1
  apply le_of_tendsto hlim
  filter_upwards [hscale, hstat, hcount] with i hsi hzi hci
  calc
    _ ≤ ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        (huangPositiveCount S X r : ℝ) / scale i ∂wpProbability G (gs i) (ns i) := by
      apply integral_mono hzi (hci.1.div_const _)
      intro X
      exact div_le_div_of_nonneg_right
        ((le_abs_self _).trans (source_cutoff_abs_le_count S RH X r hr F hF hzero)) hsi.le
    _ = (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        (huangPositiveCount S X r : ℝ) ∂wpProbability G (gs i) (ns i)) / scale i :=
      integral_div _ _
    _ ≤ C * Real.sqrt r := (div_le_iff₀ hsi).mpr (by nlinarith [hci.2])

end WP.V5.Spectral.LowTailTransfer
