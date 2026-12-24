import Papers.WP.Proof.Spectral.Cusps.ActualShenWuVanishingGap
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap

/-! The fast-density branch of the phase diagram on the literal
constants-perpendicular spectral gap of the original WP surface. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortFillingGeometry WP.Geometry.HyperbolicModel
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.CriticalActualGap
open WP.V5.Stage1.ActualSourceNoncompact WP.Spectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  (T : MulticurveTopology.{u, v, w, z} G H) (C : CollarGeometry G H T)
  (RG : MulticurveRestrictionGeometry G H T)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)

include C RG Cuts in
/-- At the actual short-pants cutoff the same noncompact Laplacian has
its genuine spectral gap bounded by the trial, with the zero mode removed. -/
theorem source_actual_gap_le_two_short_pants
    {g n : ℕ} (hs : WP.Stable g n) (hg : 1 ≤ g) (hn : 0 < n)
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (hL : 0 < L) (hSmall : L ≤ 1 / 48)
    (hPants : 2 ≤ H.pantsCount X L) :
    0 ≤ sourceActualGap W hG g n X ∧ sourceActualGap W hG g n X ≤ 6 * L := by
  obtain ⟨lam, hLam, hEig⟩ := source_two_short_pants_actual_eigenvalue T C RG AC Cuts W hG
    hs hg X L hL hSmall hPants
  have hnc := actual_source_cusp_not_compact W g n hs X hn
  rw [sourceActualGap, dite_eq_left hs]
  let Γ := (sourceLift W g n hs X).group
  let graph := hG g n hs X
  change 0 ≤ ActualOperator.spectralGap Γ graph ∧ ActualOperator.spectralGap Γ graph ≤ 6 * L
  rw [(ActualOperator.finite_area_noncompact_gap Γ graph hnc).1]
  have hnonneg : ∀ x ∈ ({(1 / 4 : ℝ)} ∪ {lam | 0 < lam ∧ lam < 1 / 4 ∧
      ActualPDE.IsL2PdeEigenvalue (sourceLift W g n hs X).group lam}), 0 ≤ x := by
    intro x hx
    rcases hx with hx | hx
    · have : x = (1 / 4 : ℝ) := hx
      rw [this]
      norm_num
    · exact hx.1.le
  refine ⟨le_csInf ⟨1/4, Or.inl rfl⟩ hnonneg, ?_⟩
  apply le_trans (csInf_le (show BddBelow _ from ⟨0, hnonneg⟩) (Or.inr ?_)) hLam.2
  exact ⟨hLam.1, hLam.2.trans_lt (by linarith), (eigenvalue_iff_pde _ _ _).mp hEig⟩

include C RG Cuts in
/-- The same original WP gap tends to zero in the fast-cusp branch of
Corollary 15.9. The measurable pants event controls the actual gap error. -/
theorem wp_actual_fast_density_gap_zero (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop atTop)
    (e : ℝ) (he : 0 < e) :
    Tendsto (fun g => (wpProbability G g (n g)).real
      {X | e ≤ |sourceActualGap W hG g (n g) X - 0|}) atTop (𝓝 0) := by
  let L := shenWuLength n
  let K (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) := {X | 2 ≤ H.pantsCount X (L g)}
  have hK (g : ℕ) : MeasurableSet (K g) :=
    measurableSet_le measurable_const (H.measurable_pantsCount (L g))
  have hcounts := wp_shenWu_length_pants_at_least T C MI 2 n hn
  have hn₂ := fast_cusps_eventually_two n hn
  have hP := wpProbability_eventually_probability P G n (hn₂.mono fun _ h => by omega)
  have hCompl : Tendsto (fun g => (wpProbability G g (n g)).real (K g)ᶜ) atTop (𝓝 0) := by
    have hsub : Tendsto (fun g => 1 - (wpProbability G g (n g)).real (K g)) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hcounts
    apply hsub.congr'
    filter_upwards [hP] with g hProb
    let : IsProbabilityMeasure (wpProbability G g (n g)) := hProb
    rw [measureReal_compl (hK g), probReal_univ]
  have hL := shenWuLength_tendsto_zero n hn
  have hL6 : Tendsto (fun g => 6 * L g) atTop (𝓝 0) := by simpa [L] using hL.const_mul 6
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hCompl
  filter_upwards [hP, hn₂, eventually_ge_atTop (2 : ℕ),
    hL.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 48)),
    hL6.eventually (gt_mem_nhds he)] with g hProb hn' hg hLsmall h6e
  let : IsProbabilityMeasure (wpProbability G g (n g)) := hProb
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hLpos : 0 < L g := by
    have hg0 : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hn0 : 0 < (n g : ℝ) := by exact_mod_cast (show 0 < n g by omega)
    exact Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hg0) hn0)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro X hx hPants
  obtain ⟨h0, hle⟩ := source_actual_gap_le_two_short_pants T C RG AC Cuts W hG
    hs (by omega) (by omega) X (L g) hLpos hLsmall.le hPants
  change e ≤ |sourceActualGap W hG g (n g) X - 0| at hx
  rw [sub_zero, abs_of_nonneg h0] at hx
  exact (not_lt_of_ge hx) (hle.trans_lt h6e)

end WP.V5.Spectral.ShortPantsResidual
