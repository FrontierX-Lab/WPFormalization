import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningScoreLawTransfer
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCapScorePointProcess
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreNoEscape
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkLaw
import Papers.WP.Proof.RandomGeometry.QuadraticLengthIntensity
import Papers.WP.Proof.Probability.PoissonTruncation

/-! Removing the mark truncation in Appendix Q.5 on the original WP process. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory ProbabilityTheory WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.EndpointWaists
open WP.V5.Stage1.PruningScoreLawTransfer
open scoped NNReal ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

/-- Time intensity after restricting the Gamma mark to one bounded interval. -/
def compactMarkScoreIntensity (a b : ℝ) : Measure ℝ≥0 :=
  ((capMarkGammaLaw : Measure ℝ) (Ioc a b)) • quadraticLengthIntensity

instance (a b : ℝ) : IsFiniteMeasureOnCompacts (compactMarkScoreIntensity a b) :=
  IsFiniteMeasureOnCompacts.smul quadraticLengthIntensity (measure_ne_top _ _)

/-- The compact-mark joint prefix consequence of Lemma 18.2 for the
original physical cap-score counts. The limit intensity is the mass of
that mark interval under Gamma(1/2,1), times (2t,dt). -/
def CompactMarkPrefixPoissonLaws (n : ℕ → ℕ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
    IsPoissonPointProcessLaw ℝ≥0 (compactMarkScoreIntensity a b) Q ∧
    ∀ (d : ℕ) (s : Fin d → ℝ≥0),
      LawConverges (fun g => wpProbability G g (n g))
        (fun _g X i => (originalCapScorePoint H X (Ioc a b)).count ℝ≥0 (nnrealPrefixWindow (s i)))
        (Q : Measure (PointMeasure ℝ≥0))
        (fun (ξ : PointMeasure ℝ≥0) i => ξ.count ℝ≥0 (nnrealPrefixWindow (s i)))

private def markWindow (K : ℕ) : Set ℝ := Ioc (((K : ℝ) + 2)⁻¹) ((K : ℝ) + 2)

private lemma markWindow_pos (K : ℕ) : 0 < ((K : ℝ) + 2)⁻¹ := by positivity

private lemma markWindow_ordered (K : ℕ) : ((K : ℝ) + 2)⁻¹ < (K : ℝ) + 2 := by
  have h₁ : 1 < (K : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) K]
  exact ((inv_lt_one₀ (zero_lt_one.trans h₁)).mpr h₁).trans h₁

private lemma markWindow_monotone : Monotone markWindow := by
  intro k m hkm x hx
  have hk : 0 < (k : ℝ) + 2 := by positivity
  have hm : 0 < (m : ℝ) + 2 := by positivity
  have hcast : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
  have hle : (k : ℝ) + 2 ≤ (m : ℝ) + 2 := by linarith only [hcast]
  exact ⟨((inv_le_inv₀ hm hk).mpr hle).trans_lt hx.1, hx.2.trans hle⟩

private lemma large_markWindow_contains (m M : ℝ) (hm : 0 < m) :
    ∃ K : ℕ, ∀ k ≥ K, Icc m M ⊆ markWindow k := by
  obtain ⟨K, hK⟩ := exists_nat_gt (max m⁻¹ M)
  refine ⟨K, fun k hk => Subset.trans ?_ (markWindow_monotone hk)⟩
  intro v hv
  have hkpos : 0 < (K : ℝ) + 2 := by positivity
  have hminv := (le_max_left m⁻¹ M).trans_lt hK
  have hM := (le_max_right m⁻¹ M).trans_lt hK
  have hleft : ((K : ℝ) + 2)⁻¹ < m := by
    have hlt : m⁻¹ < (K : ℝ) + 2 := by linarith only [hminv]
    simpa only [inv_inv] using (inv_lt_inv₀ hkpos (inv_pos.mpr hm)).mpr hlt
  exact ⟨hleft.trans_le hv.1, hv.2.trans (by linarith only [hM])⟩

private lemma markWindow_gamma_tendsto_one :
    Tendsto (fun k => ((capMarkGammaLaw : Measure ℝ) (markWindow k)).toNNReal)
      atTop (𝓝 1) := by
  have hUnion : (⋃ k, markWindow k) = Ioi (0 : ℝ) := by
    ext v
    constructor
    · intro hv
      obtain ⟨k, hk⟩ := mem_iUnion.mp hv
      exact (markWindow_pos k).trans hk.1
    · intro hv
      obtain ⟨k, hk⟩ := large_markWindow_contains v v hv
      exact mem_iUnion.mpr ⟨k, hk k le_rfl ⟨le_rfl, le_rfl⟩⟩
  have hμ : (capMarkGammaLaw : Measure ℝ) (Ioi 0) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Ioi).mp capMarkGammaLaw_ae_pos
  have h := tendsto_measure_iUnion_atTop (μ := (capMarkGammaLaw : Measure ℝ)) markWindow_monotone
  rw [hUnion, hμ] at h
  apply NNReal.tendsto_coe.1
  simpa only [Function.comp_def, ENNReal.toReal_one, NNReal.coe_one,
    ENNReal.coe_toNNReal_eq_toReal] using
    (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h

private def capMarkBadEvent (n : ℕ → ℕ) (W : ℝ≥0) (K g : ℕ) :
    Set (G.Moduli g (n g) (fun _ => 0)) :=
  {X | 0 < capScoreCount H X (W : ℝ) (markWindow K)ᶜ}

include T MI in
private theorem capMarkBadEvent_small (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hs : Tendsto (fun g : ℕ => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) (W : ℝ≥0)
    (η : ℝ) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ᶠ g in atTop,
      (wpProbability G g (n g)).real (capMarkBadEvent H n W K g) ≤ η := by
  obtain ⟨m, M, hm, _, hbound⟩ := subcubic_capScoreCount_compact_mark_restriction H T MI
    n hn hs (W : ℝ) η W.coe_nonneg hη
  obtain ⟨K₀, hK₀⟩ := large_markWindow_contains m M hm
  refine ⟨K₀, fun K hK => ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hg₁ hng
  have hsub : capMarkBadEvent H n W K g ⊆
      {X | 0 < capScoreCount H X (W : ℝ) (Icc m M)ᶜ} := by
    intro X hx
    obtain ⟨γ, S, hS, hScore, hMark⟩ :=
      (capScoreCount_pos_iff H hg₁ hng X _ _).mp hx
    apply (capScoreCount_pos_iff H hg₁ hng X _ _).mpr
    exact ⟨γ, S, hS, hScore, fun hin => hMark (hK₀ K hK hin)⟩
  have hprob : wpProbability G g (n g) (capMarkBadEvent H n W K g) ≤ ENNReal.ofReal η :=
    (measure_mono hsub).trans hg.2.1
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprob).trans_eq
    (ENNReal.toReal_ofReal hη.le)

private theorem prefix_count_eq_outside_mark_bad (n : ℕ → ℕ) (W : ℝ≥0) (K g : ℕ)
    (hg : 1 ≤ g) (hng : 2 ≤ n g) (X : G.Moduli g (n g) (fun _ => 0))
    (hX : X ∉ capMarkBadEvent H n W K g) (t : ℝ≥0) (ht : t ≤ W) :
    (originalCapScorePoint H X univ).count ℝ≥0 (nnrealPrefixWindow t) =
      (originalCapScorePoint H X (markWindow K)).count ℝ≥0 (nnrealPrefixWindow t) := by
  simp only [originalCapScorePoint_prefix_count H hg hng]
  have hz : capScoreCount H X t (markWindow K)ᶜ = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hp
    obtain ⟨γ, S, hS, hScore, hMark⟩ := (capScoreCount_pos_iff H hg hng X _ _).mp hp
    exact hX ((capScoreCount_pos_iff H hg hng X _ _).mpr ⟨γ, S, hS,
      hScore.trans (show (t : ℝ) ≤ W from ht), hMark⟩)
  simpa only [hz, add_zero] using (capScoreCount_add_compl H X t (markWindow K)).symm

include T MI in
/-- The compact-mark laws and the two original WP mark tails yield the
all-mark cap-score law in the genuine vague topology. -/
theorem original_cap_score_poisson_law_of_compact_prefixes (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hs : Tendsto (fun g : ℕ => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (hcompact : CompactMarkPrefixPoissonLaws H n) (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun _g X => originalCapScorePoint H X univ) Q id := by
  classical
  let μ (g : ℕ) := wpProbability G g (n g)
  let Y (K g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :=
    originalCapScorePoint H X (markWindow K)
  let Xall (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := originalCapScorePoint H X univ
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hm (marks : Set ℝ) : ∀ᶠ g in atTop,
      AEMeasurable (fun X => originalCapScorePoint H X marks) (μ g) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), hn₂] with g hg hng
    exact originalCapScorePoint_aemeasurable H hg hng marks (μ g)
  apply pointMeasure_vague_of_semiring_count_laws_proved ℝ≥0 μ Xall hprob (hm univ)
    quadraticLengthIntensity nnrealRationalWindows (nnrealRationalWindows_basis _) Q hQ
  intro d B hB hd
  have hex (i : Fin d) : ∃ ab : ℚ × ℚ, nnrealRationalWindow ab.1 ab.2 = B i := hB i
  choose ab hab using hex
  let t : Fin (d + d) → ℝ≥0 := Fin.addCases
    (fun i => Real.toNNReal (ab i).1) (fun i => Real.toNNReal (ab i).2)
  let F (v : Fin (d + d) → ℕ) (i : Fin d) :=
    if ((ab i).2 : ℝ) < 0 then 0 else
      if 0 ≤ ((ab i).1 : ℝ) then v (Fin.natAdd d i) - v (Fin.castAdd d i)
      else v (Fin.natAdd d i)
  have hF : Continuous F := continuous_of_discreteTopology
  have he (ξ : PointMeasure ℝ≥0) :
      F (fun i => ξ.count ℝ≥0 (nnrealPrefixWindow (t i))) = windowCountVector ℝ≥0 B ξ := by
    funext i
    change _ = ξ.count ℝ≥0 (B i)
    rw [← hab i]
    simpa only [F, t, Fin.addCases_left, Fin.addCases_right] using
      rational_window_count_of_prefixes ξ (ab i).1 (ab i).2
  let W : ℝ≥0 := Finset.univ.sup t
  let rK (K : ℕ) := windowRates ℝ≥0
    (compactMarkScoreIntensity (((K : ℝ) + 2)⁻¹) ((K : ℝ) + 2)) B
  have hmeas (A : Set ℝ) : ∀ᶠ g in atTop,
      AEMeasurable (fun X => windowCountVector ℝ≥0 B (originalCapScorePoint H X A)) (μ g) :=
    (hm A).mono (fun _ hmj => (Measurable.of_eval
      (fun i => pointMeasure_vague_count_measurable (B i))).comp_aemeasurable hmj)
  apply lawConverges_poisson_of_truncations μ
    (fun g X => windowCountVector ℝ≥0 B (Xall g X))
    (fun K g X => windowCountVector ℝ≥0 B (Y K g X)) rK
    (windowRates ℝ≥0 quadraticLengthIntensity B) hprob (hmeas univ)
    (fun K => hmeas (markWindow K)) (capMarkBadEvent H n W)
  · intro K
    exact Eventually.of_forall (fun g =>
      measurableSet_lt measurable_const (capScoreCount_measurable H g (n g) W _))
  · intro K
    filter_upwards [eventually_ge_atTop (1 : ℕ), hn₂] with g hg hng
    intro X hX
    have heq : (fun i => (Xall g X).count ℝ≥0 (nnrealPrefixWindow (t i))) =
        fun i => (Y K g X).count ℝ≥0 (nnrealPrefixWindow (t i)) := by
      funext i
      exact prefix_count_eq_outside_mark_bad H n W K g hg hng X hX (t i)
        (Finset.le_sup (Finset.mem_univ i))
    rw [← he (Xall g X), ← he (Y K g X), heq]
  · exact capMarkBadEvent_small H T MI n hn hs W
  · intro K
    obtain ⟨QK, hQK, hprefix⟩ := hcompact _ _ (markWindow_pos K) (markWindow_ordered K)
    have hv := lawConverges_continuous_map μ _ (QK : Measure (PointMeasure ℝ≥0)) _
      (hprefix (d + d) t) F hF
    intro f
    have hint : (∫ ξ, f (windowCountVector ℝ≥0 B ξ) ∂(QK : Measure (PointMeasure ℝ≥0))) =
        ∫ v, f (id v) ∂productPoissonMeasure (rK K) := by
      exact (hQK d B hd).integral_comp f.continuous.measurable.aestronglyMeasurable
    simpa only [he, Y, markWindow, hint] using hv f
  · intro i
    simpa only [rK, windowRates, compactMarkScoreIntensity, markWindow, Measure.smul_apply,
      smul_eq_mul, ENNReal.toNNReal_mul, one_mul] using
        markWindow_gamma_tendsto_one.mul_const (quadraticLengthIntensity (B i).carrier).toNNReal

end WP.V5.Stage1.PruningCapScoreComparison
