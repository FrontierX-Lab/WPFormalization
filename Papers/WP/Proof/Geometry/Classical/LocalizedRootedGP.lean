import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Papers.WP.Proof.Geometry.CompactBallRestriction.ProperGP
import Papers.WP.Proof.Geometry.CompactBallRestriction.ShellLimit
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.NestedBalls
import Papers.WP.Proof.Geometry.CompactGHPMetric.Pairing

/-! The actual compact-ball criterion for the original localized rooted GP
distance of Athreya, Löhr and Winter. The proof uses the original sum cost and
the unnormalized closed-ball comap measures, including at off-support roots. -/

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace WP.V5.MeasuredGeometry.ClassicalProposal

def ALWLocalizedGPTarget : Prop :=
  ∀ (Xn : ℕ → ProperPointedMeasured) (X : ProperPointedMeasured),
    Tendsto (fun n => localGP (Xn n) X) atTop (𝓝 0) ↔
      ∀ r : ℝ≥0, 0 < r → NullRadialBoundary X.toPointedMeasured r →
        Tendsto (fun n => compactGP
          (closedBallSpace (Xn n).toPointedMeasured r)
          (closedBallSpace X.toPointedMeasured r)) atTop (𝓝 0)

end WP.V5.MeasuredGeometry.ClassicalProposal

namespace WP.V5.MeasuredGeometry.Classical

open CompactBallRestriction

private theorem ballGP_le_of_outer_ballGP_lt (X Y : ProperPointedMeasured)
    (r R : ℝ≥0) (hr : r ≤ R) (δ : ℝ) (hδ : 0 < δ)
    (hcost : compactGP (X.closedBall R).toPointedMeasured
      (Y.closedBall R).toPointedMeasured < δ) :
    compactGP (X.closedBall r).toPointedMeasured (Y.closedBall r).toPointedMeasured ≤
      2 * δ + (Y.measure (radialShell Y.root r δ)).toReal := by
  let X' := (X.closedBall R).toProper
  let Y' := (Y.closedBall R).toProper
  let _ : IsFiniteMeasure X'.measure := (X.closedBall R).finite
  let _ : IsFiniteMeasure Y'.measure := (Y.closedBall R).finite
  have hball := compactGP_ball_le_of_compactGP_lt X' Y' r δ hδ hcost
  have hNested (A : ProperPointedMeasured) :
      compactGP (A.closedBall r).toPointedMeasured
        ((A.closedBall R).toProper.closedBall r).toPointedMeasured = 0 := by
    have hGHP := compact_ghp_zero_of_rooted_measured_isometry
      (A.closedBall r) ((A.closedBall R).toProper.closedBall r)
      (ProperTruncation.nested_closedBall_measured_isometry A.toPointedMeasured r R hr)
    exact le_antisymm
      ((CompactMeasuredComparison.compactGP_le_compactGHP _ _).trans_eq hGHP)
      (CompactMeasuredComparison.compactGP_nonneg _ _)
  let gp := fun A B : CompactPointedMeasured => compactGP A.toPointedMeasured B.toPointedMeasured
  have hgp := RepresentativeInfimum.distance_invariant (fun A B => gp A B = 0) gp
    compact_gp_symm compact_gp_triangle (fun _ _ => Iff.rfl)
    (X.closedBall r) (X'.closedBall r) (Y.closedBall r) (Y'.closedBall r)
    (hNested X) (hNested Y)
  change compactGP (X.closedBall r).toPointedMeasured (Y.closedBall r).toPointedMeasured = _ at hgp
  have hShell : Y'.measure (radialShell Y'.root r δ) ≤ Y.measure (radialShell Y.root r δ) := by
    let y₀ : closedBall Y.root (R : ℝ) := ⟨Y.root, mem_closedBall_self R.property⟩
    change (Y.measure.comap (Subtype.val : closedBall Y.root (R : ℝ) → Y))
      (radialShell y₀ r δ) ≤ _
    rw [comap_subtype_coe_apply isClosed_closedBall.measurableSet]
    apply measure_mono
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hFinite : Y.measure (radialShell Y.root r δ) ≠ ⊤ :=
    ne_top_of_le_ne_top (isCompact_closedBall Y.root (↑r + 2 * δ)).measure_lt_top.ne
      (measure_mono sdiff_subset)
  rw [hgp]
  exact hball.trans (add_le_add le_rfl (ENNReal.toReal_mono hFinite hShell))

private theorem exists_small_shell (Y : ProperPointedMeasured) (r : ℝ≥0)
    (hnull : NullRadialBoundary Y.toPointedMeasured r) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ 2 * δ + (Y.measure (radialShell Y.root r δ)).toReal < ε := by
  let S := closedBall Y.root ((r : ℝ) + 1)
  let μ := Y.measure.restrict S
  let _ : IsFiniteMeasure μ :=
    ⟨by
      change Y.measure.restrict S univ < ⊤
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall Y.root ((r : ℝ) + 1)).measure_lt_top⟩
  have hμ : μ (sphere Y.root r) = 0 :=
    le_antisymm ((Measure.restrict_le_self (μ := Y.measure) (s := S) _).trans hnull.le) zero_le
  have hs : Tendsto (fun δ : ℝ => (μ (radialShell Y.root r δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (radialShell_mass_tendsto_zero μ Y.root r hμ)
  have hlin : Tendsto (fun δ : ℝ => 2 * δ) (𝓝[>] 0) (𝓝 (2 * 0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun δ : ℝ => 2 * δ + (μ (radialShell Y.root r δ)).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_add] using hlin.add hs
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hsmall, hbound⟩ := (hp.and (hm.and (ht.eventually (Iio_mem_nhds hε)))).exists
  have hsub : radialShell Y.root r δ ⊆ S := by
    exact sdiff_subset.trans (closedBall_subset_closedBall (by linarith))
  have hset : MeasurableSet (radialShell Y.root r δ) :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  rw [show μ (radialShell Y.root r δ) = Y.measure (radialShell Y.root r δ) by
    rw [Measure.restrict_apply hset, inter_eq_left.mpr hsub]] at hbound
  exact ⟨δ, hδ, hbound⟩

private theorem positive_localGP_of_ballGP_ge (X Y : ProperPointedMeasured)
    (r : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (ε : ℝ)
    (hShell : 2 * δ + (Y.measure (radialShell Y.root r δ)).toReal < ε)
    (hcost : ε ≤ compactGP (X.closedBall r).toPointedMeasured (Y.closedBall r).toPointedMeasured) :
    Real.exp (-(↑r + 2)) * min 1 δ ≤ localGP X Y := by
  let a : ℝ := r
  let I := Icc (a + 1) (a + 2)
  let c := Real.exp (-(a + 2)) * min 1 δ
  let f := fun s : ℝ => Real.exp (-s) * min 1
    (compactGP (X.closedBall s.toNNReal).toPointedMeasured
      (Y.closedBall s.toNNReal).toPointedMeasured)
  have hI : I ⊆ Ioi (0 : ℝ) := by
    intro s hs
    exact (show 0 < a + 1 by positivity).trans_le hs.1
  have hi : IntegrableOn f (Ioi 0) volume := ProperCosts.ball_gp_integrable X Y
  have hlower : ∀ s ∈ I, c ≤ f s := by
    intro s hs
    have hR : r ≤ s.toNNReal := by
      change a ≤ (s.toNNReal : ℝ)
      exact (le_add_of_nonneg_right (by norm_num)).trans (hs.1.trans (Real.le_coe_toNNReal s))
    have hTop : δ ≤ compactGP (X.closedBall s.toNNReal).toPointedMeasured
        (Y.closedBall s.toNNReal).toPointedMeasured := by
      by_contra! hTop
      exact (hcost.trans (ballGP_le_of_outer_ballGP_lt X Y r s.toNNReal hR δ hδ hTop)).not_gt hShell
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg hs.2)) (min_le_min_left _ hTop)
      (le_min zero_le_one hδ.le) (Real.exp_pos _).le
  calc
    c = ∫ _ in I, c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith),
        show a + 2 - (a + 1) = 1 by ring, one_smul]
    _ ≤ ∫ s in I, f s := setIntegral_mono_on
      (integrableOn_const isCompact_Icc.measure_lt_top.ne (by finiteness))
      (hi.mono_set hI) measurableSet_Icc hlower
    _ ≤ ∫ s in Ioi 0, f s := setIntegral_mono_set hi (ae_of_all _ fun s =>
      mul_nonneg (Real.exp_pos _).le (le_min zero_le_one
        (CompactMeasuredComparison.compactGP_nonneg (X.closedBall s.toNNReal)
          (Y.closedBall s.toNNReal)))) (ae_of_all _ hI)

theorem localized_rooted_gp : ClassicalProposal.ALWLocalizedGPTarget := by
  intro Xn X
  constructor
  · intro h r _ hnull
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall fun n => ha.trans_le
        (CompactMeasuredComparison.compactGP_nonneg ((Xn n).closedBall r) (X.closedBall r))
    · intro ε hε
      obtain ⟨δ, hδ, hShell⟩ := exists_small_shell X r hnull ε hε
      have hc : 0 < Real.exp (-(↑r + 2)) * min 1 δ :=
        mul_pos (Real.exp_pos _) (lt_min zero_lt_one hδ)
      filter_upwards [h.eventually (Iio_mem_nhds hc)] with n hn
      by_contra! hn'
      exact hn.not_ge (positive_localGP_of_ballGP_ge (Xn n) X r δ hδ ε hShell hn')
  · intro h
    have hbad : {r : ℝ | X.measure (sphere X.root r) ≠ 0}.Countable := by
      simpa only [sphere, pos_iff_ne_zero] using
        Measure.countable_meas_level_set_pos (μ := X.measure)
          (g := fun x : X => dist x X.root) (by fun_prop)
    have hnull : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), X.measure (sphere X.root r) = 0 :=
      ae_iff.mpr (hbad.measure_zero _)
    apply ProperCosts.capped_exp_integral_tendsto_zero
      (fun n r => compactGP ((Xn n).closedBall r).toPointedMeasured (X.closedBall r).toPointedMeasured)
      (fun n => ProperCosts.ball_gp_measurable (Xn n) X)
      (fun n r => CompactMeasuredComparison.compactGP_nonneg ((Xn n).closedBall r) (X.closedBall r))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnull] with r hr hm
    refine h r.toNNReal (Real.toNNReal_pos.mpr hr) ?_
    change X.measure (sphere X.root (r.toNNReal : ℝ)) = 0
    exact (Real.coe_toNNReal r hr.le).symm ▸ hm

end WP.V5.MeasuredGeometry.Classical
