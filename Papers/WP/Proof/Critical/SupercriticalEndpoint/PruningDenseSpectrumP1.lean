import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumLimit
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningCompactCapLimit
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapNonstarLimit

/-! The P.1 cap law and its use in the dense spectrum of Equation (18.7). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry WP.V5.DenseCapCount
open WP.V5.DenseShifts WP.Spectral.RelativeGeodesic WP.V5.Stage1.PruningScoreLawTransfer
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal _root_.Topology

open WP.V5.DenseAllrCutCode WP.V5.EndpointWaists

section CapLaw

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G) (T : MulticurveTopology.{u, v, w, z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include T C MI in
private theorem compact_cap_remainder (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (r : ℕ) (s t a b : Fin (r + 1) → ℝ) (hs : ∀ i, 0 ≤ s i)
    (hst : ∀ i, s i ≤ t i) (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i) :
    Tendsto (fun g => remainderCapRectangleMoment H T g (n g) (r + 1) s t a b) atTop (𝓝 0) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (r + 1)))
    a Finset.univ_nonempty
  have ht (j : Fin (r + 1)) : 0 ≤ t j := (hs j).trans (hst j)
  have hb (j : Fin (r + 1)) : 0 ≤ b j := ((ha j).trans (hab j)).le
  exact remainderCapRectangleMoment_tendsto_zero T C MI n hn hsub (r + 1) s t a b
    (∑ j, t j) (∑ j, b j) (a i) (Finset.sum_nonneg fun j _ => ht j)
    (Finset.sum_nonneg fun j _ => hb j) (ha i) hs hst
    (fun j => Finset.single_le_sum (fun k _ => ht k) (Finset.mem_univ j))
    (fun j => Finset.single_le_sum (fun k _ => hb k) (Finset.mem_univ j))
    (fun j => hi j (Finset.mem_univ j))

include T C MI in
/-- Lemma 18.2 on each compact positive mark interval, with the genuine
Poisson law of the score point measure on the original WP space. -/
theorem original_compact_cap_poisson (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (a b : ℝ) (ha : 0 < a) (hab : a < b) :
    ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 (compactMarkScoreIntensity a b) Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g (X : G.Moduli g (n g) (fun _ => 0)) => originalCapScorePoint H X (Ioc a b)) Q id :=
  original_compact_cap_poisson_of_remainder H T C MI n hn hsub
    (compact_cap_remainder H T C MI n hn hsub) a b ha hab

include T C MI in
/-- The joint compact-mark count law actually supplied by P.1 to Q.5. -/
theorem original_compact_cap_prefix_poisson_laws (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0)) :
    CompactMarkPrefixPoissonLaws H n :=
  original_compact_cap_prefix_laws_of_remainder H T C MI n hn hsub
    (compact_cap_remainder H T C MI n hn hsub)

include T C MI in
/-- The unmarked cap-score limit on the original WP space. -/
theorem original_cap_score_poisson (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (Q : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun _g X => originalCapScorePoint H X univ) Q id :=
  original_cap_score_poisson_law_of_compact_prefixes H T MI n hn hsub
    (original_compact_cap_prefix_poisson_laws H T C MI n hn hsub) Q hQ

include T C MI in
/-- Joint convergence on disjoint score-and-mark rectangles, allowing the
compact positive mark intervals to vary between the count coordinates. -/
theorem original_marked_cap_disjoint_rectangle_count_law (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    {d : ℕ} (s t : Fin d → ℝ≥0) (a b : Fin d → ℝ) (hst : ∀ i, s i ≤ t i)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hdis : Pairwise (fun i j => Disjoint
      (Ioc (s i : ℝ) (t i) ×ˢ Ioc (a i) (b i)) (Ioc (s j : ℝ) (t j) ×ˢ Ioc (a j) (b j)))) :
    LawConverges (fun g => wpProbability G g (n g))
      (fun _g X i => (originalCapScorePoint H X (Ioc (a i) (b i))).count ℝ≥0
        (nnrealIocWindow (s i) (t i)))
      (productPoissonMeasure (fun i => Real.toNNReal (((t i : ℝ) ^ 2 - (s i : ℝ) ^ 2) *
        (capMarkGammaLaw : Measure ℝ).real (Ioc (a i) (b i))))) id := by
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  apply factorial_moments_poisson_from_mixed_moments _ _ hprob
  · filter_upwards [eventually_ge_atTop (1 : ℕ),
      (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    refine (Measurable.of_eval ?_).aemeasurable
    intro i
    simp_rw [PointMeasure.count_nnrealIoc, originalCapScorePoint_prefix_count H hg hng]
    exact (capScoreCount_measurable H g (n g) (t i) _).sub
      (capScoreCount_measurable H g (n g) (s i) _)
  · intro α
    have hm := original_compact_cap_mixed_factorial_limits H T C MI n hn hsub
      (compact_cap_remainder H T C MI n hn hsub) s t a b hst ha hab hdis α
    exact hm

end CapLaw

/-- Equation (18.7) on the same original source with all positive subquarter
multiplicities. The paper-internal M.1 premise is the Q.5 Neumann input. -/
theorem source_dense_spectral_poisson_from_m1
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (B : SourceBundle A AC.complete_domain) (W : ClassicalWPSource B)
    (hGraph : SourceGraphCertificates W) (R : SpectralClassicalRegularity W hGraph)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T)
    (hm1 : ∀ {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
      (o : T.Orbit g n r) (f : Fin r → H.Primitive g n X) (ho : T.orbitMem o X f)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
      let B := A.model g n X
      let hcomplete := AC.complete_domain g n X
      letI : DiscreteTopology l.group := source_lift_discrete B.surface l
      letI : IsCancelSMul l.group ℍ := source_lift_free B.surface l
      let F₀ := physicalCut A X f
      let F := cutClasses B.surface hcomplete B.curves l F₀
      let hs := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hcomplete
        B.curves l F₀ (physicalCut_simple A T AC o X f ho)
      let hd := WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hcomplete
        B.curves l F₀ (physicalCut_disjoint A T AC o X f ho)
      ∀ (x : ℍ) (hx : x ∈ cutOpen l.group F),
        FiniteCutLemmaM1 l.group (source_lift_finite_area B.surface hcomplete l) F hs hd x hx)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (hw : PersistenceWindow P n)
    : ∃ Q : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => sourceDenseSpectrumPoint W hGraph R g (n g)) Q id := by
  let Q := poissonPointProcessLaw quadraticLengthIntensity
  have hQ : IsPoissonPointProcessLaw ℝ≥0 quadraticLengthIntensity Q :=
    poissonPointProcessLaw_isPoisson quadraticLengthIntensity
  let c : ℝ := 1 / (4 * Real.pi)
  have hc : 0 < c := by dsimp [c]; positivity
  have hcδ : 2 * Real.pi * c < 1 := by
    change 2 * Real.pi * (1 / (4 * Real.pi)) < 1
    rw [mul_one_div, div_lt_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_pos]
  have hsub := WP.V5.Stage1.PruningRetainedStarComparison.persistence_subcubic P n hn hw
  exact ⟨Q, hQ, source_dense_spectral_poisson_transfer_from_compact_cap_laws
    A T AC Cuts B W hGraph R C MI RG hm1 n hn hw 1 8 c one_pos le_rfl hc hcδ Q hQ
    (original_compact_cap_prefix_poisson_laws H T C MI n hn hsub)⟩

end WP.V5.Stage1.PruningCapScoreComparison
