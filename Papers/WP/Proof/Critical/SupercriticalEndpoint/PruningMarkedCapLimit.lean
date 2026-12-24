import Papers.WP.Proof.Local.ActualSourceCuspLabels
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningMarkedCapRectangleBasis
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningDenseSpectrumP1
import Papers.WP.Proof.RandomGeometry.V5Dense.NativeMarkedCapCounts

/-! The joint marked Poisson convergence of the original cap process in
Lemma 18.2, in its actual product-space vague topology. -/

noncomputable section
set_option autoImplicit false
universe u v w z

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Filter MeasureTheory WP.External WP.Probability WP.RandomGeometry
open WP.V5.DenseGeometry WP.V5.DenseCapCount WP.V5.DenseShifts WP.V5.EndpointWaists
open scoped _root_.Topology NNReal ENNReal

private def zeroScoreFiber : Set CapScoreMarkSpace := {0} ×ˢ univ

private lemma capScoreMarkIntensity_zeroScoreFiber : capScoreMarkIntensity zeroScoreFiber = 0 := by
  rw [zeroScoreFiber, capScoreMarkIntensity, Measure.prod_prod, measure_singleton, zero_mul]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)

private lemma originalMarkedCapPoint_zeroScoreFiber {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (X : G.Moduli g n (fun _ => 0)) :
    (originalMarkedCapPoint H X).toMeasure zeroScoreFiber = 0 := by
  have h := originalMarkedCapPoint_prefix_mass H hg hn X 0 univ MeasurableSet.univ
  have hI : Iic (0 : ℝ≥0) = {0} := by
    ext x
    exact (show x ≤ (0 : ℝ≥0) ↔ x = 0 from nonpos_iff_eq_zero)
  rw [hI, preimage_univ, originalCapScorePoint_no_zero H hg hn X univ] at h
  exact h

variable (T : MulticurveTopology.{u, v, w, z} G H)
  (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)

include T C MI in
/-- The first conclusion of Lemma 18.2, with one joint vague Poisson law on
score times the positive mark axis and the original WP sample. -/
theorem original_marked_cap_poisson (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ)^3) atTop (𝓝 0)) :
    ∃ Q : ProbabilityMeasure (PointMeasure CapScoreMarkSpace),
      IsPoissonPointProcessLaw CapScoreMarkSpace capScoreMarkIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g (X : G.Moduli g (n g) (fun _ => 0)) => originalMarkedCapPoint H X) Q id := by
  let μ := fun g => wpProbability G g (n g)
  let Ξ := fun g (X : G.Moduli g (n g) (fun _ => 0)) => originalMarkedCapPoint H X
  let Q := poissonPointProcessLaw capScoreMarkIntensity
  have hQ : IsPoissonPointProcessLaw CapScoreMarkSpace capScoreMarkIntensity Q :=
    poissonPointProcessLaw_isPoisson capScoreMarkIntensity
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hΞ : ∀ᶠ g in atTop, AEMeasurable (Ξ g) (μ g) :=
    Eventually.of_forall fun _ => (originalMarkedCapPoint_measurable H).aemeasurable
  refine ⟨Q, hQ, ?_⟩
  apply pointMeasure_vague_of_semiring_count_laws_proved CapScoreMarkSpace μ Ξ hprob hΞ
    capScoreMarkIntensity capRationalRectangleWindows capRationalRectangleWindows_basis Q hQ
  intro d B hB hdis
  choose s₀ t₀ a b₀ hBshape using fun i => capRationalRectangleWindow_shape (hB i)
  let t (i : Fin d) := Real.toNNReal (t₀ i : ℝ)
  let s (i : Fin d) := if a i < b₀ i then min (Real.toNNReal (s₀ i : ℝ)) (t i) else t i
  let b (i : Fin d) : CapPositiveMark := if a i < b₀ i then b₀ i else
    ⟨(a i : ℝ) + 1, by
      change 0 < (a i : ℝ) + 1
      exact add_pos (show 0 < (a i : ℝ) from (a i).property) zero_lt_one⟩
  have hst (i : Fin d) : s i ≤ t i := by
    by_cases h : a i < b₀ i <;> simp [s, h]
  have hab (i : Fin d) : (a i : ℝ) < (b i : ℝ) := by
    by_cases h : a i < b₀ i
    · simp only [b, ite_eq_left h]
      exact h
    · simp only [b, ite_eq_right h]
      exact lt_add_of_pos_right _ zero_lt_one
  let D (i : Fin d) := capProductWindow (nnrealIocWindow (s i) (t i)) (capMarkIocWindow (a i) (b i))
  have hD (i : Fin d) : (B i).carrier \ zeroScoreFiber = (D i).carrier := by
    rw [hBshape]
    change (nnrealRationalWindow (s₀ i) (t₀ i)).carrier ×ˢ Ioc (a i) (b₀ i) \
      ({0} ×ˢ univ) = Ioc (s i) (t i) ×ˢ Ioc (a i) (b i)
    rw [prod_sdiff_prod, sdiff_univ, prod_empty, empty_union, nnreal_rational_window_sdiff_zero]
    by_cases hi : a i < b₀ i
    · simp [s, t, b, hi]
    · rw [Ioc_eq_empty_of_le (le_of_not_gt hi), prod_empty]
      simp [s, hi]
  have hdis' : Pairwise (fun i j : Fin d => Disjoint
      (Ioc (s i : ℝ) (t i : ℝ) ×ˢ Ioc (a i : ℝ) (b i : ℝ))
      (Ioc (s j : ℝ) (t j : ℝ) ×ˢ Ioc (a j : ℝ) (b j : ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    let y : CapScoreMarkSpace := ⟨⟨x.1, (s i).property.trans hxi.1.1.le⟩,
      ⟨x.2, (a i).property.trans hxi.2.1⟩⟩
    have hy (p : Fin d) (hp : x ∈ Ioc (s p : ℝ) (t p : ℝ) ×ˢ Ioc (a p : ℝ) (b p : ℝ)) :
        y ∈ (B p).carrier := by
      have hpy : y ∈ (D p).carrier := hp
      rw [← hD] at hpy
      exact hpy.1
    exact Set.disjoint_left.mp (hdis hij) (hy i hxi) (hy j hxj)
  have hrate (i : Fin d) : windowRates CapScoreMarkSpace capScoreMarkIntensity B i =
      Real.toNNReal (((t i : ℝ)^2 - (s i : ℝ)^2) *
        (capMarkGammaLaw : Measure ℝ).real (Ioc (a i : ℝ) (b i : ℝ))) := by
    apply ENNReal.coe_inj.mp
    rw [windowRates_coe, ← measure_sdiff_null capScoreMarkIntensity_zeroScoreFiber, hD]
    change capScoreMarkIntensity (Ioc (s i) (t i) ×ˢ Ioc (a i) (b i)) =
      ENNReal.ofReal (((t i : ℝ)^2 - (s i : ℝ)^2) *
        (capMarkGammaLaw : Measure ℝ).real (Ioc (a i : ℝ) (b i : ℝ)))
    rw [capScoreMarkIntensity, Measure.prod_prod, quadraticLengthIntensity_Ioc,
      positiveCapMarkIntensity_Ioc, Measure.real,
      ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [funext hrate]
  have hlim := original_marked_cap_disjoint_rectangle_count_law H T C MI n hn hsub
    s t (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) hst (fun i => (a i).property) hab hdis'
  intro f
  apply (hlim f).congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  congr 1
  funext X
  congr 1
  funext i
  change (originalCapScorePoint H X (Ioc (a i : ℝ) (b i : ℝ))).count ℝ≥0 (nnrealIocWindow (s i) (t i)) =
    (originalMarkedCapPoint H X).count CapScoreMarkSpace (B i)
  rw [← originalMarkedCapPoint_Ioc_count H hg hng X (s i) (t i) (hst i)]
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [← PointMeasure.count_spec, ← PointMeasure.count_spec]
  change (originalMarkedCapPoint H X).toMeasure (D i).carrier =
    (originalMarkedCapPoint H X).toMeasure (B i).carrier
  rw [← hD, measure_sdiff_null (originalMarkedCapPoint_zeroScoreFiber H hg hng X)]

section Native

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.HyperbolicPacking WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.V5.Stage1.TrueCutRecording
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
variable {H} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)

/-- A genuine cap has a strictly positive physical waist and therefore no zero score. -/
theorem nativeMarkedCapPoint_zero_score {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (X : G.Moduli g n (fun _ => 0)) :
    (nativeMarkedCapPoint A hc T β X).toMeasure ({0} ×ˢ (univ : Set CapPositiveMark)) = 0 := by
  change (nativeMarkedCapPoint A hc T β X).toMeasure zeroScoreFiber = 0
  have h := nativeMarkedCapPoint_prefix_mass A hc T β hg hn X 0 univ MeasurableSet.univ
  have hI : Iic (0:ℝ≥0) = {0} := by
    ext x
    exact (show x ≤ (0:ℝ≥0) ↔ x = 0 from nonpos_iff_eq_zero)
  rw [hI,preimage_univ,←zeroScoreFiber] at h
  have hEmpty : IsEmpty (NativeScoreCapCandidates A hc T β X 0 univ) := ⟨fun c => by
    let B := A.model g n X
    let l := chosenSourceLift B.surface
    let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
    let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
    let γ := c.2.2.val.val 0
    have hPos : 0 < B.curves.length γ := by
      rw [←primitiveEquiv_length B.surface (hc g n X) B.curves l]
      exact Classes.length_pos l.group _
    have hL := c.2.2.val.property.2.2.2 0
    change B.curves.length γ ≤ capScoreRadius P g n (c.1.val+2) 0 at hL
    simp only [capScoreRadius,zero_mul,zero_div] at hL
    exact hPos.not_ge hL⟩
  let : IsEmpty (NativeScoreCapCandidates A hc T β X 0 univ) := hEmpty
  have hz : Fintype.card (NativeScoreCapCandidates A hc T β X 0 univ) = 0 :=
    Fintype.card_of_isEmpty
  rwa [NNReal.coe_zero,hz,Nat.cast_zero] at h

set_option maxHeartbeats 1500000 in
include C MI Slices in
/-- The actual native marked cap process in Lemma 18.2 converges in the
original product-space vague topology. Both coordinates and all physical
waist multiplicities come from the same original WP sample. -/
theorem original_native_marked_cap_poisson (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hsub : Tendsto (fun g => (n g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _ => 0), Fin (n g) ≃
      ParabolicCuspClass (chosenAmbientWPLift W₀ g (n g) X).group)
    (hLabels : ∀ g (hs : WP.Stable g (n g)), WP.V5.SourceCuspLabels.SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g (n g)) (β g) hs) :
    ∃ Q : ProbabilityMeasure (PointMeasure CapScoreMarkSpace),
      IsPoissonPointProcessLaw CapScoreMarkSpace capScoreMarkIntensity Q ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g (X : G.Moduli g (n g) (fun _ => 0)) => nativeMarkedCapPointAtLift A hc T X
          (chosenAmbientWPLift W₀ g (n g) X) (β g X)) Q id := by
  let μ := fun g => wpProbability G g (n g)
  let Ξ := fun g (X : G.Moduli g (n g) (fun _ => 0)) => nativeMarkedCapPoint A hc T (β g) X
  let Q := poissonPointProcessLaw capScoreMarkIntensity
  have hQ := poissonPointProcessLaw_isPoisson capScoreMarkIntensity
  have hprob := WP.Spectral.wpProbability_eventually_probability P G n
    ((dense_cusps_tendsto n hn).eventually_ge_atTop 1)
  have hΞ : ∀ᶠ g in atTop, AEMeasurable (Ξ g) (μ g) := by
    filter_upwards [eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
    exact (nativeMarkedCapPoint_measurable A hc T (β g) W₀ Slices MI hg hng (hLabels g _)).aemeasurable
  refine ⟨Q,hQ,?_⟩
  change LawConverges μ Ξ Q id
  apply pointMeasure_vague_of_semiring_count_laws_proved CapScoreMarkSpace μ Ξ hprob hΞ
    capScoreMarkIntensity capRationalRectangleWindows capRationalRectangleWindows_basis Q hQ
  intro d B hB hdis
  choose s₀ t₀ a b₀ hBshape using fun i => capRationalRectangleWindow_shape (hB i)
  let t (i : Fin d) := Real.toNNReal (t₀ i : ℝ)
  let s (i : Fin d) := if a i < b₀ i then min (Real.toNNReal (s₀ i : ℝ)) (t i) else t i
  let b (i : Fin d) : CapPositiveMark := if a i < b₀ i then b₀ i else
    ⟨(a i : ℝ) + 1, by
      change 0 < (a i : ℝ) + 1
      exact add_pos (show 0 < (a i : ℝ) from (a i).property) zero_lt_one⟩
  have hst (i : Fin d) : s i ≤ t i := by
    by_cases h : a i < b₀ i <;> simp [s, h]
  have hab (i : Fin d) : (a i : ℝ) < (b i : ℝ) := by
    by_cases h : a i < b₀ i
    · simp only [b, ite_eq_left h]
      exact h
    · simp only [b, ite_eq_right h]
      exact lt_add_of_pos_right _ zero_lt_one
  let D (i : Fin d) := capProductWindow (nnrealIocWindow (s i) (t i)) (capMarkIocWindow (a i) (b i))
  have hD (i : Fin d) : (B i).carrier \ zeroScoreFiber = (D i).carrier := by
    rw [hBshape]
    change (nnrealRationalWindow (s₀ i) (t₀ i)).carrier ×ˢ Ioc (a i) (b₀ i) \
      ({0} ×ˢ univ) = Ioc (s i) (t i) ×ˢ Ioc (a i) (b i)
    rw [prod_sdiff_prod, sdiff_univ, prod_empty, empty_union, nnreal_rational_window_sdiff_zero]
    by_cases hi : a i < b₀ i
    · simp [s, t, b, hi]
    · rw [Ioc_eq_empty_of_le (le_of_not_gt hi), prod_empty]
      simp [s, hi]
  have hdis' : Pairwise (fun i j : Fin d => Disjoint
      (Ioc (s i : ℝ) (t i : ℝ) ×ˢ Ioc (a i : ℝ) (b i : ℝ))
      (Ioc (s j : ℝ) (t j : ℝ) ×ˢ Ioc (a j : ℝ) (b j : ℝ))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    let y : CapScoreMarkSpace := ⟨⟨x.1, (s i).property.trans hxi.1.1.le⟩,
      ⟨x.2, (a i).property.trans hxi.2.1⟩⟩
    have hy (p : Fin d) (hp : x ∈ Ioc (s p : ℝ) (t p : ℝ) ×ˢ Ioc (a p : ℝ) (b p : ℝ)) :
        y ∈ (B p).carrier := by
      have hpy : y ∈ (D p).carrier := hp
      rw [← hD] at hpy
      exact hpy.1
    exact Set.disjoint_left.mp (hdis hij) (hy i hxi) (hy j hxj)
  have hrate (i : Fin d) : windowRates CapScoreMarkSpace capScoreMarkIntensity B i =
      Real.toNNReal (((t i : ℝ)^2 - (s i : ℝ)^2) *
        (capMarkGammaLaw : Measure ℝ).real (Ioc (a i : ℝ) (b i : ℝ))) := by
    apply ENNReal.coe_inj.mp
    rw [windowRates_coe, ← measure_sdiff_null capScoreMarkIntensity_zeroScoreFiber, hD]
    change capScoreMarkIntensity (Ioc (s i) (t i) ×ˢ Ioc (a i) (b i)) =
      ENNReal.ofReal (((t i : ℝ)^2 - (s i : ℝ)^2) *
        (capMarkGammaLaw : Measure ℝ).real (Ioc (a i : ℝ) (b i : ℝ)))
    rw [capScoreMarkIntensity, Measure.prod_prod, quadraticLengthIntensity_Ioc,
      positiveCapMarkIntensity_Ioc, Measure.real,
      ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [funext hrate]
  have hlim := original_native_marked_rectangle_count_law A hc T W₀ Slices MI C n hn hsub β hLabels
    s t (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) hst (fun i => (a i).property) hab hdis'
  let T₀ := ∑ i, (t i:ℝ)
  let B₀ := ∑ i, (b i:ℝ)
  have ht₀ (i : Fin d) : (t i:ℝ) ≤ T₀ :=
    Finset.single_le_sum (fun j _ => (t j).property) (Finset.mem_univ i)
  have hb₀ (i : Fin d) : (b i:ℝ) ≤ B₀ :=
    Finset.single_le_sum (f:=fun j : Fin d => (b j:ℝ)) (fun j _ => (b j).property.le) (Finset.mem_univ i)
  intro f
  apply (hlim f).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),(dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hg hng
  congr 1
  funext X
  congr 1
  funext i
  apply Nat.cast_injective (R:=ℝ≥0∞)
  rw [windowCountVector,←PointMeasure.count_spec]
  calc
    _ = (Ξ g X).toMeasure (D i).carrier :=
      (nativeMarkedCapPoint_rectangle_count A hc T (β g) X T₀ hg hng B₀ s t
        (fun j => (a j:ℝ)) (fun j => (b j:ℝ)) i (hst i) (ht₀ i)
        (Ioc_subset_Ioc (a i).property.le (hb₀ i))).symm
    _ = (Ξ g X).toMeasure (B i).carrier := by
      rw [←hD]
      exact measure_sdiff_null (nativeMarkedCapPoint_zero_score T A hc hg hng (β g) X)

end Native

end WP.V5.Stage1.PruningCapScoreComparison
