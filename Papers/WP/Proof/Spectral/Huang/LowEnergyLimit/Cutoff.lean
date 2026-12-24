import Papers.WP.Proof.Spectral.ModelSpectrum.FirstGapContinuity
import Papers.WP.Proof.Spectral.Huang.PositiveDensityLimit.ApproximationLimit
import Mathlib.Topology.UrysohnsLemma

noncomputable section
set_option autoImplicit false
open scoped Topology CompactlySupported
namespace WP.V5.Spectral.LowTailTransfer
open MeasureTheory Set Filter
open WP.V5.Task2.CriticalMoving

/-- A compact physical-energy cutoff retains zero and the whole closed prefix. -/
theorem physical_prefix_cutoff (s r : ℝ) (hsr : s < r) (hr : r < 1 / 4) :
    ∃ F : C_c(ActualOperator.LowEnergy, ℝ),
      (∀ e, 0 ≤ F e ∧ F e ≤ 1) ∧
      (∀ e, e.val ≤ s → F e = 1) ∧
      (∀ e, r ≤ e.val → F e = 0) := by
  let : LocallyCompactSpace ActualOperator.LowEnergy :=
    (isLocallyClosed_Ico : IsLocallyClosed (Ico (0 : ℝ) (1 / 4))).locallyCompactSpace
  have hk := WP.V5.Stage1.CriticalActualGap.lowEnergy_prefix_compact s (hsr.trans hr)
  have hc : IsClosed {e : ActualOperator.LowEnergy | r ≤ e.val} :=
    isClosed_le continuous_const continuous_subtype_val
  have hd : Disjoint {e : ActualOperator.LowEnergy | e.val ≤ s}
      {e : ActualOperator.LowEnergy | r ≤ e.val} := by
    apply disjoint_left.mpr
    intro e hes her
    exact (not_le_of_gt hsr) (her.trans hes)
  obtain ⟨f, hone, hzero, hcompact, hrange⟩ :=
    exists_continuous_one_zero_of_isCompact hk hc hd
  exact ⟨⟨f, hcompact⟩, hrange, fun e he => hone he, fun e he => hzero he⟩

/-- The compact prefix mass is bounded by any nonnegative cutoff integral.
The prefix is closed and includes physical energy zero. -/
theorem prefix_mass_le_cutoff_integral (nu : Measure ActualOperator.LowEnergy)
    [IsLocallyFiniteMeasure nu] (s : ℝ) (F : C_c(ActualOperator.LowEnergy, ℝ))
    (hF : ∀ e, 0 ≤ F e) (hone : ∀ e, e.val ≤ s → F e = 1) :
    nu {e | e.val ≤ s} ≤ ENNReal.ofReal (∫ e, F e ∂nu) := by
  apply (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport).measure_le_integral
    (ae_of_all _ hF)
  intro e he
  change 1 ≤ F e
  rw [hone e he]

/-- The actual low-tail argument needs a shrinking cutoff bound, rather than
just the fact that every approximating surface has no zero mode in its measure.
This is a pure limit-measure implication; no actual count bound is assumed proved. -/
theorem no_zero_atom_of_cutoff_sqrt_bounds
    (nu : Measure ActualOperator.LowEnergy) [IsLocallyFiniteMeasure nu]
    (C t0 : ℝ) (ht0 : 0 < t0)
    (hbound : ∀ r : ℝ, 0 < r → r ≤ t0 → r < 1 / 4 →
      ∀ F : C_c(ActualOperator.LowEnergy, ℝ),
        (∀ e, 0 ≤ F e ∧ F e ≤ 1) → (∀ e, r ≤ e.val → F e = 0) →
        (∫ e, F e ∂nu) ≤ C * Real.sqrt r) :
    nu {e | e.val = 0} = 0 := by
  let a := min t0 (1 / 8 : ℝ)
  have ha : 0 < a := lt_min ht0 (by norm_num)
  let r : ℕ → ℝ := fun j => a / ((j + 2 : ℕ) : ℝ)
  have hrpos (j : ℕ) : 0 < r j := by
    dsimp [r]
    positivity
  have hrle (j : ℕ) : r j ≤ a := by
    have hj : (1 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) j]
    exact (div_le_self ha.le hj)
  have hrt (j : ℕ) : r j ≤ t0 := (hrle j).trans (min_le_left _ _)
  have hrquarter (j : ℕ) : r j < 1 / 4 := by
    have hh := (hrle j).trans (min_le_right t0 (1 / 8 : ℝ))
    linarith
  have hmass (j : ℕ) : nu {e | e.val = 0} ≤ ENNReal.ofReal (C * Real.sqrt (r j)) := by
    obtain ⟨F, hF, hone, hzero⟩ := physical_prefix_cutoff 0 (r j) (hrpos j) (hrquarter j)
    have hle := prefix_mass_le_cutoff_integral nu 0 F (fun e => (hF e).1) hone
    have hs : {e : ActualOperator.LowEnergy | e.val = 0} ⊆ {e | e.val ≤ 0} :=
      fun e he => he.le
    exact (measure_mono hs).trans (hle.trans (ENNReal.ofReal_le_ofReal
      (hbound (r j) (hrpos j) (hrt j) (hrquarter j) F hF hzero)))
  have hrzero : Tendsto r atTop (𝓝 0) := by
    exact (tendsto_const_div_atTop_nhds_zero_nat a).comp (tendsto_add_atTop_nat 2)
  have hlim : Tendsto (fun j => ENNReal.ofReal (C * Real.sqrt (r j))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, ENNReal.ofReal_zero, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_sqrt.tendsto 0).comp hrzero |>.const_mul C)
  exact le_zero_iff.mp (ge_of_tendsto hlim (Eventually.of_forall hmass))

end WP.V5.Spectral.LowTailTransfer
