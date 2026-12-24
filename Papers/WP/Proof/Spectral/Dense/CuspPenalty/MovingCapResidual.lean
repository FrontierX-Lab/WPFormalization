import Papers.WP.Proof.Spectral.Dense.CuspPenalty.DenseResidualInitial
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyProbability
import Papers.WP.Proof.External.Classical.ActualCuspCoreDirichletCheeger

/-! Cusp-zero exclusion and residuality at thresholds that vary with the
genus. The spectral prefix and the zero-form event use the same source. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry
open WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Next
open WP.Probability WP.V5.DenseShifts WP.V5.DenseCapCount
open WP.V5.Stage1.DenseCuspZero WP.V5.Local.BorderedSource WP.V5.DenseScales
open WP.V5.Stage1.PruningCapScoreComparison
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
  (hG : SourceGraphCertificates W) (Reg : SpectralClassicalRegularity W hG)

/-- The unscaled first clause of Proposition R.1 applies to moving cutoffs. -/
theorem source_moving_cusp_zero_failure (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4))
    (n : ℕ → ℕ) (hn : DenseGrowth n) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ᶠ g in atTop, 0 < t g)
    (hTail : Tendsto (fun g => (n g : ℝ) ^ 2 / Real.sqrt (g : ℝ) * (t g) ^ 3 +
      t g / Real.sqrt (n g : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | sourceCuspZeroEta W b g (n g) X ≤ ENNReal.ofReal (t g)}) atTop (𝓝 0) := by
  obtain ⟨c,t₀,D,_,ht₀,_,hBound⟩ :=
    (source_native_cusp_zero_proposition_r1 W T RG MI Slices
      compactCoreDirichletCheeger_actual hb hSmall).1
  have hReal := hTail.const_mul c
  rw [mul_zero] at hReal
  have hEN := (ENNReal.continuous_ofReal.tendsto _).comp hReal
  rw [ENNReal.ofReal_zero] at hEN
  have hCast : Tendsto (fun g : ℕ => (g : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hEN
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hCast.eventually_ge_atTop D, hCast.eventually_gt_atTop 0,
    hn.eventually_ge_atTop D, htp, ht.eventually_lt_const ht₀] with g hg hp hgn ht₁ ht₂
  exact hBound g (n g) hg ((le_div_iff₀ hp).mp hgn) (t g) ht₁ ht₂

include Reg in
/-- Below the cusp-zero form threshold a full spectral prefix is residual.
This includes ties at the upper endpoint. -/
theorem source_initial_levels_of_rank_of_eta
    {b t : ℝ} (hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹)
    {g n : ℕ} (hs : Stable g n) (j : ℕ) (X : G.Moduli g n (fun _ => 0))
    (ht : 0 < t) (hq : t < 1 / 4)
    (hRank : (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
      (hG g n hs X) {e | e.val ≤ t})
    (hEta : ¬ sourceCuspZeroEta W b g n X ≤ ENNReal.ofReal t) :
    sourceResidualInitialLevels A T AC B W hG g n j X := by
  refine ⟨hs, t, ht, hq, hRank, ?_⟩
  intro lam hp hl
  have hbot : Cusps.cuspidalEigenspace (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X) lam = ⊥ := by
    refine le_antisymm (fun u hu => ?_) bot_le
    rw [Submodule.mem_bot]
    by_contra hne
    apply hEta
    rw [source_cusp_zero_eta_eq W b hs]
    exact (eta_le_cuspidal_eigenvalue (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas b hdeep
      (hG g n hs X) lam hp.le u hne hu).trans (ENNReal.ofReal_le_ofReal hl)
  have hSplit : Cusps.SpectralSplitIdentificationTarget (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X) :=
    Reg.splitIdentification g n hs X
  rw [hSplit.2.2.1 lam ⟨hp.le, hl.trans_lt hq⟩, hbot, bot_sup_eq]

include Reg in
/-- A moving prefix whose spectral shortfall has vanishing probability
certifies the original initial-level event as soon as its R.1 error vanishes. -/
theorem source_moving_initial_residuality (RG : MulticurveRestrictionGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (Slices : ClassicalBorderedSlices W)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4))
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) (t : ℕ → ℝ)
    (ht : Tendsto t atTop (𝓝 0)) (htp : ∀ᶠ g in atTop, 0 < t g)
    (hTail : Tendsto (fun g => (n g : ℝ) ^ 2 / Real.sqrt (g : ℝ) * (t g) ^ 3 +
      t g / Real.sqrt (n g : ℝ)) atTop (𝓝 0))
    (E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)))
    (hE : Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0))
    (hRank : ∀ᶠ g in atTop, ∀ (hs : Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)),
      X ∉ E g → (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure
        (sourceLift W g (n g) hs X).group (hG g (n g) hs X) {e | e.val ≤ t g}) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ¬ sourceResidualInitialLevels A T AC B W hG g (n g) j X}) atTop (𝓝 0) := by
  have hbExp : b ≤ b * Real.exp 1 :=
    le_mul_of_one_le_right hb.le (Real.one_le_exp (by norm_num))
  have hdeep : 1 / (2 * Real.sinh (1 / 4)) < b⁻¹ := by
    rw [one_div, inv_lt_inv₀ (by positivity) hb]
    exact hbExp.trans_lt hSmall
  have hBoth := hE.add
    (source_moving_cusp_zero_failure A T AC B W RG MI Slices hb hSmall n hn t ht htp hTail)
  rw [zero_add] at hBoth
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBoth
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hRank, htp, ht.eventually_lt_const (by norm_num : (0:ℝ) < 1 / 4),
    eventually_ge_atTop (2:ℕ)] with g hR hp hq hg
  have hs : Stable g (n g) := by unfold Stable; omega
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro X hx
  by_contra hmem
  exact hx (source_initial_levels_of_rank_of_eta A T AC B W hG Reg hdeep hs j X hp hq
    (hR hs X (fun h => hmem (Or.inl h))) (fun h => hmem (Or.inr h)))

end WP.V5.DenseGeometry
