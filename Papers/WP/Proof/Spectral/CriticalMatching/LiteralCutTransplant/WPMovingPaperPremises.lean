import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMomentDiscard
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalMixedDiscard

/-! The moving lower count and retained moment estimates on the original WP catalogue. -/

noncomputable section

set_option autoImplicit false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.Critical.DisjointPants WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.ActualMovingTests
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal _root_.Topology

universe u v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
  (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
  (n : ℕ → ℕ)
  (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
  (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)

set_option maxHeartbeats 2000000 in
-- Elaborating the same-catalogue comparison unfolds the dependent WP and spectral data.
include Cuts RG MI hc hclog in
/-- K.18 on the original WP sequence, with the closed-tail discard supplied by K.12. -/
theorem wp_moving_count_probability_of_original_catalogue
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    Tendsto (fun g => wpProbability G g (n g) {X |
      (pantsEnergyCount H X (1 / 4 - (a + η) * (cuspScale g (n g)) ^ 2) : ℝ≥0∞) ≤
        sourcePositiveCount W hG Q g (n g) (1 / 4 - a * (cuspScale g (n g)) ^ 2) X})
      atTop (𝓝 1) :=
  wp_moving_count_probability_of_original_good_discard AC Cuts W n MI D M N FF hs03
    hG Q hc hclog a η ha hη
    (wp_moving_original_good_threshold_discard AC Cuts RG MI n W hc hclog a ha)

/-- A fixed coefficient can be absorbed into an arbitrarily small power of the genus. -/
private theorem eventually_constant_mul_genus_rpow_le
    (A ρ ε : ℝ) (hGap : 0 < ε + ρ - 1 / 2) :
    ∀ᶠ g : ℕ in atTop, A * (g : ℝ) ^ (-ρ) ≤ (g : ℝ) ^ (-1 / 2 + ε) := by
  have hLarge : Tendsto (fun g : ℕ => (g : ℝ) ^ (ε + ρ - 1 / 2)) atTop atTop :=
    (tendsto_rpow_atTop hGap).comp tendsto_natCast_atTop_atTop
  filter_upwards [hLarge.eventually_ge_atTop A, eventually_ge_atTop (1 : ℕ)] with g hA hg
  have hgPos : 0 < (g : ℝ) := Nat.cast_pos.mpr (by omega)
  calc
    A * (g : ℝ) ^ (-ρ) ≤ (g : ℝ) ^ (ε + ρ - 1 / 2) * (g : ℝ) ^ (-ρ) :=
      mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hgPos.le _)
    _ = (g : ℝ) ^ (-1 / 2 + ε) := by
      rw [← Real.rpow_add hgPos]
      congr 1
      ring

/-- A strictly positive power loss below the limiting exponent 1/2. -/
private theorem exists_genus_decay_exponent (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧ 0 < ε + ρ - 1 / 2 := by
  let δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hsmall : δ ≤ ε / 2 := min_le_left _ _
  have hquarter : δ ≤ 1 / 4 := min_le_right _ _
  exact ⟨1 / 2 - δ, by linarith, by linarith, by linarith⟩

/-- The two first-moment inequalities in K.27, with a single uniform error on the
original closed lower threshold window. -/
def OriginalK27FirstMomentBounds (g : ℕ) (error : ℝ) : Prop :=
  ∀ t ∈ Ico ((cuspScale g (n g)) ^ 2) (1 / 4 : ℝ),
    let μ := wpProbability G g (n g)
    let full (X : G.Moduli g (n g) (fun _ => 0)) :=
      pantsEnergyCount H X (1 / 4 - t)
    let good (X : G.Moduli g (n g) (fun _ => 0)) :=
      retainedPantsPhysicalCount H (originalMomentCatalogue AC Cuts W n g X) t
    let mainTerm := ((n g : ℝ) * (n g - 1) / g) * edgeIntensityConstant * edgeProfileTailLength t
    |(∫ X, (full X : ℝ) ∂μ) - mainTerm| ≤ error * mainTerm ∧
      (∫ X, ((full X - good X : ℕ) : ℝ) ∂μ) ≤ error * ∫ X, (full X : ℝ) ∂μ

include RG MI hc hclog in
/-- The two relative errors have exponent at most `-1/2 + ε` for every `ε > 0`. -/
theorem wp_moving_original_k27_first_and_discard_bounds :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop,
      OriginalK27FirstMomentBounds AC Cuts W n g ((g : ℝ) ^ (-1 / 2 + ε)) := by
  intro ε hε
  obtain ⟨ρ, hρ, hρ', hGap⟩ := exists_genus_decay_exponent ε hε
  obtain ⟨hcPos, hLog⟩ := original_moving_log_waist_regime n hc hclog
  obtain ⟨A, _, _, _, hFull⟩ :=
    moving_edge_full_physical_first_pair_bounds T MI n hc hcPos hLog ρ hρ hρ'
  obtain ⟨D, _, hDrop⟩ :=
    original_moment_catalogue_relative_discard_below_half AC Cuts RG MI W n hc hclog ρ hρ'
  have hn := (weak_moving_cusps_tendsto n hcPos hLog).eventually_ge_atTop (1 : ℕ)
  unfold OriginalRetainedWindowDiscard at hDrop
  filter_upwards [hFull, hDrop, hn,
    eventually_constant_mul_genus_rpow_le A ρ ε hGap,
    eventually_constant_mul_genus_rpow_le D ρ ε hGap] with g hFull hDrop hn hA hD
  intro t ht
  obtain ⟨_, hFirst, _, _⟩ := hFull t ht
  have hMain : 0 ≤ ((n g : ℝ) * (n g - 1) / g) *
      edgeIntensityConstant * edgeProfileTailLength t := by
    have hn' : (1 : ℝ) ≤ n g := by exact_mod_cast hn
    have hIntensity : 0 ≤ edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
    exact mul_nonneg (mul_nonneg
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn')) (Nat.cast_nonneg _))
      hIntensity) ENNReal.toReal_nonneg
  have hMean : 0 ≤ ∫ X : G.Moduli g (n g) (fun _ => 0),
      (pantsEnergyCount H X (1 / 4 - t) : ℝ) ∂wpProbability G g (n g) :=
    integral_nonneg fun _ => Nat.cast_nonneg _
  have hD' : D / (g : ℝ) ^ ρ ≤ (g : ℝ) ^ (-1 / 2 + ε) := by
    rw [Real.rpow_neg (Nat.cast_nonneg g)] at hD
    simpa only [div_eq_mul_inv] using hD
  exact ⟨hFirst.trans (mul_le_mul_of_nonneg_right hA hMain),
    (hDrop t ht).trans (mul_le_mul_of_nonneg_right hD' hMean)⟩

private theorem le_csInf_mul_of_forall_le {s : Set ℝ} (hs : s.Nonempty)
    {a b : ℝ} (hB : 0 ≤ b) (h : ∀ r ∈ s, a ≤ r * b) : a ≤ sInf s * b := by
  rcases hB.eq_or_lt with hZero | hPos
  · obtain ⟨r, hr⟩ := hs
    simpa only [← hZero, mul_zero] using h r hr
  · apply (div_le_iff₀ hPos).mp
    exact le_csInf hs fun r hr => (div_le_iff₀ hPos).mpr (h r hr)

include RG MI hc hclog in
/-- One deterministic relative error bound can be used for both first moments in K.27.
It is uniform in the threshold and is bounded by every power above `-1/2`. -/
theorem wp_moving_original_k27_shared_first_moment_rate :
    ∃ loss : ℕ → ℝ,
      (∀ᶠ g : ℕ in atTop, 0 ≤ loss g ∧ OriginalK27FirstMomentBounds AC Cuts W n g (loss g)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop, loss g ≤ (g : ℝ) ^ (-1 / 2 + ε) := by
  let allowed (g : ℕ) := {r : ℝ | 0 ≤ r ∧ OriginalK27FirstMomentBounds AC Cuts W n g r}
  have hBounded (g : ℕ) : BddBelow (allowed g) := ⟨0, fun _ hr => hr.1⟩
  have hFeasible (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ g : ℕ in atTop, (g : ℝ) ^ (-1 / 2 + ε) ∈ allowed g :=
    (wp_moving_original_k27_first_and_discard_bounds AC Cuts W RG MI n hc hclog ε hε).mono
      fun g hg => ⟨Real.rpow_nonneg (Nat.cast_nonneg g) _, hg⟩
  refine ⟨fun g => sInf (allowed g), ?_, ?_⟩
  · obtain ⟨hcPos, hLog⟩ := original_moving_log_waist_regime n hc hclog
    have hn := (weak_moving_cusps_tendsto n hcPos hLog).eventually_ge_atTop (1 : ℕ)
    filter_upwards [hFeasible 1 one_pos, hn] with g hFeasible hn
    have hNonempty : (allowed g).Nonempty := ⟨_, hFeasible⟩
    refine ⟨le_csInf hNonempty (fun r hr => hr.1), ?_⟩
    intro t ht
    have hMain : 0 ≤ ((n g : ℝ) * (n g - 1) / g) *
        edgeIntensityConstant * edgeProfileTailLength t := by
      have hn' : (1 : ℝ) ≤ n g := by exact_mod_cast hn
      have hIntensity : 0 ≤ edgeIntensityConstant := by unfold edgeIntensityConstant; positivity
      exact mul_nonneg (mul_nonneg
        (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hn')) (Nat.cast_nonneg _))
        hIntensity) ENNReal.toReal_nonneg
    have hMean : 0 ≤ ∫ X : G.Moduli g (n g) (fun _ => 0),
        (pantsEnergyCount H X (1 / 4 - t) : ℝ) ∂wpProbability G g (n g) :=
      integral_nonneg fun _ => Nat.cast_nonneg _
    exact ⟨le_csInf_mul_of_forall_le hNonempty hMain (fun r hr => (hr.2 t ht).1),
      le_csInf_mul_of_forall_le hNonempty hMean (fun r hr => (hr.2 t ht).2)⟩
  · intro ε hε
    exact (hFeasible ε hε).mono fun g hg => csInf_le (hBounded g) hg

include RG MI hc hclog in
/-- The retained first-count lower estimate and second factorial moment bound in K.27
hold at every threshold in the original window, including its lower endpoint. -/
theorem wp_moving_original_k27_closed_threshold_moments
    (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2) :
    ∃ (L : ℕ → ℝ) (C Cpair : ℝ), 0 < C ∧ 0 < Cpair ∧
      (∀ᶠ g : ℕ in atTop, 0 ≤ L g ∧ L g ≤ C / (g : ℝ) ^ ρ) ∧
      OriginalRetainedClosedThresholdMoments n (originalMomentCatalogue AC Cuts W n) L Cpair := by
  obtain ⟨A, hA, hDiscard⟩ :=
    original_moment_catalogue_relative_discard_below_half AC Cuts RG MI W n hc hclog ρ hρ'
  have hRate : ∀ᶠ g : ℕ in atTop,
      0 ≤ A / (g : ℝ) ^ ρ ∧ A / (g : ℝ) ^ ρ ≤ A / (g : ℝ) ^ ρ :=
    Eventually.of_forall fun _ => ⟨by positivity, le_rfl⟩
  exact wp_moving_retained_closed_threshold_moments_of_expected_discard T MI n hc hclog
    (originalMomentCatalogue AC Cuts W n) (fun g => A / (g : ℝ) ^ ρ) A ρ hA.le hρ hρ'
    hRate (original_moment_catalogue_windows AC Cuts W n hc hclog) hDiscard

end WP.V5.Stage1.LiteralCutTransplant
