import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCompactCapMoments
import Papers.WP.Proof.Probability.PoissonProcessExistence

/-! Poisson convergence on each compact positive mark window of Lemma 18.2.
The only cap-asymptotic input to the transfer is the nonstar remainder in P.1. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.Stage1.PruningScoreLawTransfer
open scoped NNReal ENNReal _root_.Topology

private instance compactMarkScoreIntensity_locallyFinite (a b : ℝ) :
    IsLocallyFiniteMeasure (compactMarkScoreIntensity a b) := by
  constructor
  intro x
  refine ⟨Iic (x + 1), Iic_mem_nhds (by simp), ?_⟩
  rw [compactMarkScoreIntensity, Measure.smul_apply, smul_eq_mul, quadraticLengthIntensity_Iic]
  exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top

private instance compactMarkScoreIntensity_diffuse (a b : ℝ) :
    NullSingletonClass (compactMarkScoreIntensity a b) := by
  constructor
  intro x
  rw [compactMarkScoreIntensity, Measure.smul_apply, smul_eq_mul, measure_singleton, mul_zero]

/-- Clip a rational window at the origin and discard its possible zero atom.
Reversed or negative windows become empty. -/
private lemma rationalWindow_sdiff_zero (s t : ℚ) :
    (nnrealRationalWindow s t).carrier \ {0} =
      Ioc (min (Real.toNNReal (s : ℝ)) (Real.toNNReal (t : ℝ))) (Real.toNNReal (t : ℝ)) := by
  ext x
  change (((s : ℝ) < (x : ℝ) ∧ (x : ℝ) ≤ t) ∧ x ≠ 0) ↔
    min (Real.toNNReal (s : ℝ)) (Real.toNNReal (t : ℝ)) < x ∧ x ≤ Real.toNNReal (t : ℝ)
  by_cases h : x = 0
  · simp [h]
  · have hx : 0 < (x : ℝ) := NNReal.coe_pos.mpr (bot_lt_iff_ne_bot.mpr h)
    have hleft : Real.toNNReal (s : ℝ) < x ↔ (s : ℝ) < (x : ℝ) := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal']
      exact max_lt_iff.trans (and_iff_left hx)
    have htop : x ≤ Real.toNNReal (t : ℝ) ↔ (x : ℝ) ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal', le_max_iff]
      exact or_iff_left hx.not_ge
    rw [min_lt_iff, hleft, htop]
    constructor
    · rintro ⟨⟨hs, ht⟩, _⟩
      exact ⟨Or.inl hs, ht⟩
    · rintro ⟨hs | hs, ht⟩
      · exact ⟨⟨hs, ht⟩, h⟩
      · exact False.elim ((htop.mpr ht).not_gt hs)

private lemma measure_rationalWindow_eq_clipped {μ : Measure ℝ≥0} (hzero : μ {0} = 0)
    (s t : ℚ) :
    μ (nnrealRationalWindow s t).carrier =
      μ (Ioc (min (Real.toNNReal (s : ℝ)) (Real.toNNReal (t : ℝ))) (Real.toNNReal (t : ℝ))) := by
  rw [← rationalWindow_sdiff_zero, measure_sdiff_null hzero]

lemma compactMarkScoreIntensity_Ioc (a b : ℝ) (s t : ℝ≥0) :
    compactMarkScoreIntensity a b (Ioc s t) = ENNReal.ofReal
      (((t : ℝ)^2 - (s : ℝ)^2) * (capMarkGammaLaw : Measure ℝ).real (Ioc a b)) := by
  rw [compactMarkScoreIntensity, Measure.smul_apply, smul_eq_mul, quadraticLengthIntensity_Ioc,
    mul_comm]
  unfold Measure.real
  rw [ENNReal.ofReal_mul']
  · rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · exact ENNReal.toReal_nonneg

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) (T : MulticurveTopology.{u, v, w, z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include T C MI in
/-- The nonstar estimate of P.1 suffices for the genuine vague law on an
arbitrary compact positive mark window. -/
theorem original_compact_cap_poisson_of_remainder (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (hrem : ∀ (r : ℕ) (s t a b : Fin (r+1) → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, s i ≤ t i) → (∀ i, 0 < a i) → (∀ i, a i < b i) →
      Tendsto (fun g => remainderCapRectangleMoment H T g (n g) (r+1) s t a b) atTop (𝓝 0))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 (compactMarkScoreIntensity a b) Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g (X : G.Moduli g (n g) (fun _ => 0)) => originalCapScorePoint H X (Ioc a b)) Q id := by
  let ν := compactMarkScoreIntensity a b
  let Q := poissonPointProcessLaw ν
  have hQ : IsPoissonPointProcessLaw ℝ≥0 ν Q := poissonPointProcessLaw_isPoisson ν
  let μ := fun g => wpProbability G g (n g)
  let Ξ := fun g (X : G.Moduli g (n g) (fun _ => 0)) => originalCapScorePoint H X (Ioc a b)
  have hg := eventually_ge_atTop (1 : ℕ)
  have hn₂ := (dense_cusps_tendsto n hn).eventually_ge_atTop 2
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hΞ : ∀ᶠ g in atTop, AEMeasurable (Ξ g) (μ g) := by
    filter_upwards [hg, hn₂] with g hg hn
    exact originalCapScorePoint_aemeasurable H hg hn _ _
  refine ⟨Q, hQ, ?_⟩
  apply pointMeasure_vague_of_semiring_mixed_factorials_proved ℝ≥0 μ Ξ hprob hΞ
    ν nnrealRationalWindows (nnrealRationalWindows_basis ν) Q hQ
  intro d B hB hdis α
  have hex (i : Fin d) : ∃ ab : ℚ × ℚ, nnrealRationalWindow ab.1 ab.2 = B i := hB i
  choose AB hAB using hex
  let t (i : Fin d) := Real.toNNReal ((AB i).2 : ℝ)
  let s (i : Fin d) := min (Real.toNNReal ((AB i).1 : ℝ)) (t i)
  have hs (i : Fin d) : s i ≤ t i := min_le_right _ _
  have hd (i : Fin d) : (nnrealIocWindow (s i) (t i)).carrier = (B i).carrier \ {0} := by
    rw [← hAB, rationalWindow_sdiff_zero]
    rfl
  have hproduct : Pairwise (fun i j : Fin d => Disjoint
      (Ioc (s i : ℝ) (t i : ℝ) ×ˢ Ioc a b) (Ioc (s j : ℝ) (t j : ℝ) ×ˢ Ioc a b)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hx₀ : 0 ≤ x.1 := ((s i).property.trans (mem_Ioc.mp hxi.1).1.le)
    let y : ℝ≥0 := ⟨x.1, hx₀⟩
    have hy (k : Fin d) (hx : x.1 ∈ Ioc (s k : ℝ) (t k : ℝ)) : y ∈ (B k).carrier := by
      have hh : y ∈ (nnrealIocWindow (s k) (t k)).carrier := hx
      rw [hd k] at hh
      exact hh.1
    exact Set.disjoint_left.mp (hdis hij) (hy i hxi.1) (hy j hxj.1)
  have hrate (i : Fin d) : (windowRates ℝ≥0 ν B i : ℝ≥0∞) =
      ENNReal.ofReal (((t i : ℝ)^2 - (s i : ℝ)^2) *
        (capMarkGammaLaw : Measure ℝ).real (Ioc a b)) := by
    rw [windowRates_coe, ← hAB i, measure_rationalWindow_eq_clipped (measure_singleton _)]
    exact compactMarkScoreIntensity_Ioc a b (s i) (t i)
  simp only [hrate]
  apply (original_compact_cap_mixed_factorial_limits H T C MI n hn hsub hrem
    s t (fun _ => a) (fun _ => b) hs (fun _ => ha) (fun _ => hab) hproduct α).congr'
  filter_upwards [hg, hn₂] with g hg hn
  congr 1
  funext X
  apply Finset.prod_congr rfl
  intro i _
  change _ = (((Ξ g X).count ℝ≥0 (B i)).descFactorial (α i) : ℝ≥0∞)
  congr 2
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [← PointMeasure.count_spec, ← PointMeasure.count_spec, hd i,
    measure_sdiff_null (originalCapScorePoint_no_zero H hg hn X _)]

include T C MI in
/-- P.1's nonstar block gives the exact compact-mark joint prefix input for
Appendix Q.5, on the original WP space. -/
theorem original_compact_cap_prefix_laws_of_remainder (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 0))
    (hrem : ∀ (r : ℕ) (s t a b : Fin (r+1) → ℝ),
      (∀ i, 0 ≤ s i) → (∀ i, s i ≤ t i) → (∀ i, 0 < a i) → (∀ i, a i < b i) →
      Tendsto (fun g => remainderCapRectangleMoment H T g (n g) (r+1) s t a b) atTop (𝓝 0)) :
    CompactMarkPrefixPoissonLaws H n := by
  intro a b ha hab
  obtain ⟨Q, hQ, hlim⟩ := original_compact_cap_poisson_of_remainder H T C MI n hn hsub
    hrem a b ha hab
  refine ⟨Q,hQ,?_⟩
  intro d s
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hΞ : ∀ᶠ g in atTop, AEMeasurable (fun (X : G.Moduli g (n g) (fun _ => 0)) =>
      originalCapScorePoint H X (Ioc a b)) (wpProbability G g (n g)) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hn
    exact originalCapScorePoint_aemeasurable H hg hn _ _
  exact prefix_vector_law_of_point_law _ _ hprob hΞ Q
    (fun t => poisson_pointMeasure_no_atom_at (compactMarkScoreIntensity a b) Q hQ t
      (measure_singleton t)) hlim s

end WP.V5.Stage1.PruningCapScoreComparison
