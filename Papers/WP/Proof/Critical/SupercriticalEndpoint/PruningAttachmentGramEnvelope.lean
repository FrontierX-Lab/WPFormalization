import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGramOrbit
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentPhysicalEnvelope
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedJointEvent
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWindowErrors
import Papers.WP.Proof.Geometry.CoherentSL.Chosen

/-! Pointwise control of the exact complete-layout Q.7 observable. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z

open Set MeasureTheory Filter
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.RandomGeometry.PlanarCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.PruningRetainedArea
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.DenseGeometry
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.PruningRetainedStarComparison

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

set_option maxHeartbeats 2800000 in
-- The actual envelope applies to every realization of a complete cut layout.
/-- The exact measurable supremum of the physical complete-layout norms
is bounded by the original WP pair-moment envelope. -/
theorem completePruningAttachmentGram_le_envelope
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (X : G.Moduli g n (fun _ => 0)) (hg : 17 ≤ g) (hn : 1 ≤ n)
    (δ b τ : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hbπ : b ≤ Real.pi / 3) (hδ : δ ≤ b / 4) (hcollar : δ < 2 * Real.arsinh 1) :
    completePruningAttachmentGram T δ b τ X ≤ pruningAttachmentEnvelope T τ δ X := by
  classical
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  apply (completePruningAttachmentGram_le_iff_native T A AC Cuts X l
    (by omega) δ b τ hsmall hδ _).mpr
  intro r o κ ho _ hPlan hlen _F p hp hY
  let D := T.cut o
  let U := orbitPlanarSides D
  have hU (e : Fin r) : D.IsSide e (U e) ∧ D.SideGenus (U e) 0 := by
    obtain ⟨S, V, hs, hgV, _⟩ := hPlan e
    exact orbitPlanarSides_isSide _ _ ⟨V, hs, hgV⟩
  let hside : ∀ e, D.IsSide e (U e) := fun e => (hU e).1
  let hgen : ∀ e, D.SideGenus (U e) 0 := fun e => (hU e).2
  have hlabel (e : Fin r) : H.planarSide (κ e) = some (D.cuspSet (U e)) :=
    (T.planarSide_iff o X κ ho (by omega) e _).mpr ⟨U e, hside e, hgen e, rfl⟩
  obtain ⟨root, hR, _⟩ := exists_unique_genus_root D (by omega) (T.cut_connected o)
    (T.cut_euler o) (fun e => ⟨U e, hside e, hgen e⟩)
  have hRoot (e : Fin r) : root ∉ U e := root_not_mem_planar_side D (T.cut_connected o)
    (fun e => ⟨U e, hside e⟩) root (by omega) e (U e) (hside e) (hgen e)
  unfold nativeCutAttachmentGram
  dsimp only
  split
  next hGood =>
    have hA := actual_trimmed_area_cusp_lower T A AC o X κ ho l
      (by omega) b δ hb hsmall hbπ hδ hlen
    have hM := (div_le_div_of_nonneg_right hA (by norm_num : (0 : ℝ) ≤ 2)).trans hGood.2
    exact originalAttachmentGramNorm_le_wp_envelope T A AC Cuts o X κ ho l C
      hg hn p hp hY U b τ δ hb hsmall hδ hcollar hlen hside hgen hlabel root hRoot hM hGood.1
  next _ => simpa only [ENNReal.ofReal_zero] using
    (zero_le : 0 ≤ pruningAttachmentEnvelope T τ δ X)

/-- The exact Borel complete-layout Gram observable has the Q.7
expectation bound at the original scale `δ * R ^ 3 * √η`. -/
theorem complete_pruning_attachment_gram_mean_le_uniform
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ → ℕ, DenseGrowth n → ∀ᶠ g in atTop, ∀ R δ b : ℝ, 0 ≤ R → 0 ≤ δ → δ ≤ 1 →
      0 ≤ b → b ≤ (2 * Real.exp 1)⁻¹ → b ≤ Real.pi / 3 →
      δ ≤ b / 4 → δ < 2 * Real.arsinh 1 →
      let τ := R / denseS P g (n g)
      (∫⁻ X, completePruningAttachmentGram T δ b τ X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (K * (δ * R ^ 3 * Real.sqrt (denseEta g (n g)))) := by
  obtain ⟨K, hK, hEnv⟩ := pruning_attachment_envelope_mean_le_uniform T MI
  refine ⟨K, hK, ?_⟩
  intro n hn
  filter_upwards [hEnv n hn, eventually_ge_atTop 17,
    (WP.V5.DenseShifts.dense_cusps_tendsto n hn).eventually_ge_atTop 1] with g hEnvG hg hng
  intro R δ b hR hδ₀ hδ₁ hb hsmall hbπ hδ hcollar
  dsimp only
  exact (lintegral_mono (fun X => completePruningAttachmentGram_le_envelope T A AC Cuts C
    X hg hng δ b _ hb hsmall hbπ hδ hcollar)).trans (hEnvG R δ hR hδ₀ hδ₁)

theorem complete_pruning_attachment_gram_mean_le
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ g in atTop, ∀ R δ b : ℝ, 0 ≤ R → 0 ≤ δ → δ ≤ 1 →
      0 ≤ b → b ≤ (2 * Real.exp 1)⁻¹ → b ≤ Real.pi / 3 →
      δ ≤ b / 4 → δ < 2 * Real.arsinh 1 →
      let τ := R / denseS P g (n g)
      (∫⁻ X, completePruningAttachmentGram T δ b τ X ∂wpProbability G g (n g)) ≤
        ENNReal.ofReal (K * (δ * R ^ 3 * Real.sqrt (denseEta g (n g)))) := by
  obtain ⟨K, hK, h⟩ := complete_pruning_attachment_gram_mean_le_uniform T A AC Cuts C MI
  exact ⟨K, hK, h n hn⟩

/-- The actual Borel Q.7 Gram observable, multiplied by its physical
Q.13 energy amplification, tends to zero in original WP probability. -/
theorem pruning_exact_attachment_window_bad_mass_tendsto_zero
    (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (C : CollarGeometry G H T)
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hw : PersistenceWindow P n) (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ) :
    Tendsto (fun g =>
      let L := Real.log ((n g : ℝ) + 2)
      let b := (Real.sqrt L)⁻¹
      let γ := a * (denseEpsilon g (n g) ^ 2 / L ^ 4)
      let A := 400 * (1 + L⁻¹ / (b * γ))
      wpProbability G g (n g) {X | ENNReal.ofReal θ ≤ ENNReal.ofReal A *
        completePruningAttachmentGram T L⁻¹ b (L ^ 2 / denseS P g (n g)) X})
      atTop (𝓝 0) := by
  obtain ⟨K, hK, hMean⟩ := complete_pruning_attachment_gram_mean_le T A AC Cuts C MI n hn
  apply persistence_attachment_envelope_tail_tendsto_zero G n hn hw a K θ ha hK.le hθ
  · intro g
    exact measurable_completePruningAttachmentGram T MI _ _ _
  · have hL := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
      (tendsto_natCast_atTop_atTop.comp (WP.V5.DenseShifts.dense_cusps_tendsto n hn)))
    filter_upwards [hMean, hL.eventually_ge_atTop (1 : ℝ), eventually_pruning_trim_bounds n hn]
      with g hm hL htrim
    dsimp only at htrim
    exact hm _ _ _ (sq_nonneg _) (inv_nonneg.mpr (zero_le_one.trans hL))
      (inv_le_one_of_one_le₀ hL) htrim.1 htrim.2.1 htrim.2.2.1 htrim.2.2.2.1 htrim.2.2.2.2

end WP.V5.Stage1.PruningAttachment
