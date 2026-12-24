import Papers.WP.Proof.Tight.JointTightBad
import Papers.WP.Proof.Tight.TightSpectrum
import Papers.WP.Proof.RandomGeometry.BoltzmannWpMixtureConsequences

/-! Tight spectra and WP mixtures using only the actual cusp insertion identities.
The moment argument of SpectrumTupleExtensions, SpectrumPoissonConvergence
and SpectrumPrefixConnectedProbability keeps all nonsimple primitive curves.
The mixture argument follows BoltzmannWpMixturePoisson and its consequences. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.GenuineChildCut.TightSpectrum
open TightBad External Set MeasureTheory Filter WP.Probability
open scoped _root_.Topology ENNReal NNReal

section Fixed

open WP.Tight WP.Tight.SpectrumTupleExtensions
open scoped NNReal _root_.Classical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {T : TightRegions G} {H : HyperbolicCurveGeometry.{u, v, w} G}

-- SpectrumTupleExtensionsBadProbability
lemma separatingSum (T : TightRegions G)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (hcusp : Input T) (MI : BuddLionsTightIntegration G T H Q A)
    (M : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j => ∑ m : Fin M, ∫⁻ X,
      (TightSeparating.tightSeparatingCount Q A (0 + m.val)
        (B / tightScale ((ns j : ℝ) / (gs j))) X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
    (fun (m : Fin M) _ => separating T Q A hcusp MI (0 + m.val) gs ns hgs B hB)

theorem badProbability (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 < B) :
    Tendsto (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j)
      {X | BadConfiguration Q X (B / tightScale ((ns j : ℝ) / (gs j)))}) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases hζtop : ζ = ∞
  · simp only [hζtop, le_top, eventually_const]
  have hζp : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
  obtain ⟨ε, he, hsmall⟩ := tight_intensity_small_window
    (ENNReal.ofReal (ζ.toReal / 2)) (ENNReal.ofReal_pos.mpr (half_pos hζp))
  have htshort : Tendsto (fun j => ∫⁻ X,
      (Nat.card {Γ : Fin 1 → Curve Q X // WindowTuple Q X (fun _ => 0)
        (fun _ => ε / tightScale ((ns j : ℝ) / (gs j))) Γ} : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 (tightIntensity (Icc (0 : ℝ) ε))) := by
    have ht := allWindows T hcusp Q A MI 1 gs ns hgs
      (fun _ => Icc (0 : ℝ) ε) (fun _ => measurableSet_Icc) ε he.le (fun _ => Subset.rfl)
    simpa only [scaled_closed_box_count_eq_window_count, zero_div, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, pow_one] using ht
  have htsep := separatingSum T Q A hcusp MI
    (⌈2 * B * (((0 : ℕ) : ℝ) + 2) / ε⌉₊ + 1) gs ns hgs (B * 2) (by positivity)
  have hgen : ∀ᶠ j in atTop, 2 * B * 2 / ε + 2 < (gs j : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp hgs).eventually_gt_atTop _
  filter_upwards [hgs.eventually_ge_atTop 2, hgen,
    htshort.eventually (gt_mem_nhds hsmall),
    htsep.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hζp)))]
    with j hj hg hjshort hjsep
  have hb := bad_mass_le_short_add_separating A D MI hj (BM (gs j) (ns j) hj) ε B he hB hg
  have hsum := add_le_add hjshort.le hjsep.le
  apply hb.trans (hsum.trans_eq ?_)
  rw [←ENNReal.ofReal_add (half_pos hζp).le (half_pos hζp).le]
  have heq : ζ.toReal / 2 + ζ.toReal / 2 = ζ.toReal := by ring
  rw [heq, ENNReal.ofReal_toReal hζtop]

-- SpectrumTupleExtensionsZeroLowerMarkedMoments
lemma smallCoordinate (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (a B : ℝ) (haB : a ≤ B) (hB : 0 ≤ B) :
    Tendsto (fun j => ∑ i : Fin r, ∫⁻ X,
      (Nat.card {Γ : Fin r → Curve Q X // GoodSetTuple Q X
        (smallCoordinateWindows r (a / tightScale ((ns j : ℝ) / (gs j)))
          (B / tightScale ((ns j : ℝ) / (gs j))) i) Γ} : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop
      (𝓝 ((r : ℝ≥0∞) * (tightIntensity (Icc (0 : ℝ) a) * tightIntensity (Icc (0 : ℝ) B) ^ (r -
        1)))) := by
  have ht (i : Fin r) := allWindows T hcusp Q A MI r gs ns hgs
    (smallCoordinateWindows r a B i)
    (fun j => by by_cases hji : j = i <;> simp only [smallCoordinateWindows, hji, ite_true,
      ite_false] <;>
      exact measurableSet_Icc) B hB
    (fun j => by
      by_cases hji : j = i
      · simp only [smallCoordinateWindows, hji, ite_true]
        exact Icc_subset_Icc le_rfl haB
      · simp only [smallCoordinateWindows, hji, ite_false]
        exact Subset.rfl)
  simp_rw [small_coordinate_intensity_product] at ht
  have hs := tendsto_finsetSum Finset.univ (fun (i : Fin r) _ => ht i)
  simpa only [small_coordinate_count_eq_scaled_count, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin] using hs

theorem nearZero (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (D : BuddLionsTightGeometry G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 < B) :
    Tendsto (fun j => ∫⁻ X, (scaledMarkedBadCount Q (gs j) r (ns j) 0 B X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  let : IsLocallyFiniteMeasure tightIntensity :=
    IsLocallyFiniteMeasure.withDensity_ofReal TightConnected.tightIntensityDensity_continuous
  have hK : (r : ℝ≥0∞) * tightIntensity (Icc (0 : ℝ) B) ^ (r - 1) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top r) (ENNReal.pow_ne_top
      isCompact_Icc.measure_lt_top.ne)
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases hζtop : ζ = ∞
  · simp only [hζtop, le_top, eventually_const]
  have hζp : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
  obtain ⟨a, ha, haB, hsmall⟩ := tight_intensity_small_window_mul_below B hB
    ((r : ℝ≥0∞) * tightIntensity (Icc (0 : ℝ) B) ^ (r - 1)) hK
    (ENNReal.ofReal (ζ.toReal / 2)) (ENNReal.ofReal_pos.mpr (half_pos hζp))
  have hsmall' : (r : ℝ≥0∞) * (tightIntensity (Icc (0 : ℝ) a) * tightIntensity (Icc (0 : ℝ) B) ^ (r
    - 1)) <
      ENNReal.ofReal (ζ.toReal / 2) := by
    convert hsmall using 1
    ac_rfl
  have hpos := badLimit T hcusp Q A MI D r gs ns hgs a B ha haB.le
  have hshort := smallCoordinate T hcusp Q A MI r gs ns hgs a B haB.le hB.le
  filter_upwards [hgs.eventually_ge_atTop 2,
    hpos.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hζp))),
    hshort.eventually (gt_mem_nhds hsmall')] with j hj hp hs
  have hb := scaled_marked_zero_lower_integral_le Q A MI (gs j) r (ns j) hj a B haB.le
  apply hb.trans ((add_le_add hp.le hs.le).trans_eq ?_)
  rw [←ENNReal.ofReal_add (half_pos hζp).le (half_pos hζp).le]
  have heq : ζ.toReal / 2 + ζ.toReal / 2 = ζ.toReal := by ring
  rw [heq, ENNReal.ofReal_toReal hζtop]

theorem marked (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (D : BuddLionsTightGeometry G T H Q A)
    (r : ℕ) (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (I : Fin r → Set ℝ) (B : ℝ) (hB : 0 < B) (hIB : ∀ i, I i ⊆ Icc (0 : ℝ) B) :
    Tendsto (fun j => ∫⁻ X, ((if BadConfiguration Q X (B / tightScale ((ns j : ℝ) / (gs j))) then
      scaledGoodSetCount Q (gs j) r (ns j) I X else 0 : ℕ) : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  have ht := nearZero T hcusp Q A MI D r gs ns hgs B hB
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  filter_upwards [ENNReal.tendsto_nhds_zero.mp ht ζ hζ] with j hj
  exact (marked_scaled_good_count_integral_le_closed_box Q (gs j) r (ns j) I B hIB).trans hj

-- SpectrumTupleExtensionsCountVectorMoments
theorem mixed
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    {d : ℕ} (W : Fin d → RelCompactBorelWindow ℝ≥0) (hd : DisjointWindows ℝ≥0 W)
    (B : ℝ≥0) (hB : 0 < (B : ℝ)) (hW : ∀ i, (W i).carrier ⊆ Iic B) :
    MixedFactorialMomentLimit (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j))
      (fun j => offBadWindowCountVector Q (gs j) (ns j) (B : ℝ) W)
      (windowRates ℝ≥0 nonseparatingLengthIntensity W) := by
  intro m
  by_cases hm : ∀ i, m i = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [connected_cusp_probability_eventually_probability (G := G) gs ns hgs] with j hj
    have := hj
    simp only [hm, Nat.descFactorial_zero, Nat.cast_one, Finset.prod_const_one, pow_zero,
      lintegral_one, measure_univ]
  · let I : Fin (∑ i, m i) → Set ℝ := flatNNRealWindows W m
    have hI : ∀ i, MeasurableSet (I i) := fun i =>
      nonnegativeIntensity_window_image_measurable _ (W ((blockIndexEquiv m).symm
        i).1).measurableSet
    have hIB : ∀ i, I i ⊆ Icc (0 : ℝ) (B : ℝ) := fun i =>
      nonnegativeIntensity_window_image_bound _ B (hW ((blockIndexEquiv m).symm i).1)
    have hgood := allWindows T hcusp Q A MI (∑ i, m i) gs ns hgs I hI
      (B : ℝ) B.2 hIB
    have hbad : Tendsto (fun j => ∫⁻ X,
        if BadConfiguration Q X ((B : ℝ) / tightScale ((ns j : ℝ) / (gs j))) then
          (scaledGoodSetCount Q (gs j) (∑ i, m i) (ns j) I X : ℝ≥0∞) else 0
        ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 0) := by
      apply (marked T hcusp Q A MI D (∑ i, m i) gs ns hgs
        I (B : ℝ) hB hIB).congr'
      apply Eventually.of_forall
      intro j
      apply lintegral_congr
      intro X
      by_cases hb : BadConfiguration Q X ((B : ℝ) / tightScale ((ns j : ℝ) / (gs j))) <;>
        simp only [hb, ite_true, ite_false, Nat.cast_zero]
    have hA : ∀ᶠ j in atTop, MeasurableSet {X : TightSurface G (gs j) 0 (ns j) (fun _ => 0) (fun _
      => 0) |
        BadConfiguration Q X ((B : ℝ) / tightScale ((ns j : ℝ) / (gs j)))} := by
      filter_upwards [hgs.eventually_ge_atTop 2] with j hj
      exact measurableSet_actual_bad_configuration (BM (gs j) (ns j) hj) _
    have ht := WP.Probability.lintegral_off_events_tendsto
      (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j))
      (fun j => {X |BadConfiguration Q X ((B : ℝ) / tightScale ((ns j : ℝ) / (gs j)))}) hA
      (fun j X => (scaledGoodSetCount Q (gs j) (∑ i, m i) (ns j) I X : ℝ≥0∞))
      (∏ i, tightIntensity (I i)) hgood hbad
    dsimp only [I] at ht
    rw [flat_intensity_product] at ht
    apply ht.congr'
    apply Eventually.of_forall
    intro j
    apply lintegral_congr
    intro X
    have hp := congrArg (fun q : ℕ => (q : ℝ≥0∞))
      (off_bad_mixed_factorial_eq_scaled_good_count Q X W hd m hm B hW)
    rw [Nat.cast_prod] at hp
    by_cases hb : BadConfiguration Q X ((B : ℝ) / tightScale ((ns j : ℝ) / (gs j))) <;>
      simpa only [Set.mem_ofPred_eq, hb, ite_true, ite_false, Nat.cast_zero] using hp.symm

-- SpectrumTupleExtensionsCountVectorLaws
theorem windowLaw (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    {d : ℕ} (W : Fin d → RelCompactBorelWindow ℝ≥0) (hd : DisjointWindows ℝ≥0 W)
    (B : ℝ≥0) (hB : 0 < (B : ℝ)) (hW : ∀ i, (W i).carrier ⊆ Iic B) :
    LawConverges (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j))
      (fun j X => windowCountVector ℝ≥0 W (scaledTightPointMeasure Q (gs j) (ns j) X))
      (productPoissonMeasure (windowRates ℝ≥0 nonseparatingLengthIntensity W)) (fun z => z) := by
  let μ := fun j => TightConnected.connectedCuspProbability G (gs j) (ns j)
  let Ξ := fun j X => windowCountVector ℝ≥0 W (scaledTightPointMeasure Q (gs j) (ns j) X)
  let Y := fun j => offBadWindowCountVector Q (gs j) (ns j) (B : ℝ) W
  have hprob : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j) :=
    connected_cusp_probability_eventually_probability gs ns hgs
  have hX : ∀ᶠ j in atTop, AEMeasurable (Ξ j) (μ j) := by
    filter_upwards [hgs.eventually_ge_atTop 2] with j hj
    exact (measurable_scaled_tight_window_count_vector Q (gs j) (ns j) hj (BM _ _ hj)
      W).aemeasurable
  have hY : ∀ᶠ j in atTop, AEMeasurable (Y j) (μ j) := by
    filter_upwards [hgs.eventually_ge_atTop 2] with j hj
    exact (measurable_offBadWindowCountVector Q (gs j) (ns j) hj (BM _ _ hj) (B : ℝ) W).aemeasurable
  let E := fun j => {X : TightSurface G (gs j) 0 (ns j) (fun _ => 0) (fun _ => 0) |
    BadConfiguration Q X ((B : ℝ) / tightScale ((ns j : ℝ) / (gs j)))}
  have hE : ∀ᶠ j in atTop, MeasurableSet (E j) := by
    filter_upwards [hgs.eventually_ge_atTop 2] with j hj
    exact measurableSet_actual_bad_configuration (BM _ _ hj) _
  have hXY : ∀ᶠ j in atTop, ∀ X, X∉E j → Ξ j X = Y j X := by
    apply Eventually.of_forall
    intro j X hX
    funext i
    simp only [Y, offBadWindowCountVector, show ¬ BadConfiguration Q X
      ((B : ℝ) / tightScale ((ns j : ℝ) / (gs j))) from hX, ite_false, Ξ, windowCountVector]
  have hbad : Tendsto (fun j => (μ j).real (E j)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def, Measure.real, μ, E] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
        (badProbability T hcusp Q A MI D BM gs ns hgs (B : ℝ) hB)
  have hmom := mixed T hcusp Q A MI D BM gs ns hgs W hd B hB hW
  have hLaw := WP.External.factorial_moments_poisson_nonneg μ Y hprob hY
    (windowRates ℝ≥0 nonseparatingLengthIntensity W) hmom
  exact lawConverges_of_eq_off_bad_events μ Ξ Y _ (fun z => z) hprob hX hY E hE hXY hbad hLaw

-- SpectrumPoissonConvergence
theorem vague
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop)
    (QL : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hPPP : IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL) :
    LawConverges (fun j => wpProbability G (gs j) (ns j))
      (fun j => actualScaledTightPointMeasure Q (gs j) (ns j)) QL (fun ξ => ξ) := by
  have hΞ : ∀ᶠ j in atTop, AEMeasurable (scaledTightPointMeasure Q (gs j) (ns j))
      (TightConnected.connectedCuspProbability G (gs j) (ns j)) := by
    filter_upwards [hgs.eventually_ge_atTop 2] with j hj
    exact aemeasurable_tightLengthPointMeasure Q (BM _ _ hj) _ _
      (TightConnected.tightScale_pos _ (by positivity))
  apply lawConverges_actualScaledTightPointMeasure_of_prefix Q gs ns QL
  apply WP.External.pointMeasure_vague_of_semiring_count_laws ℝ≥0
    (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j))
    (fun j => scaledTightPointMeasure Q (gs j) (ns j))
    (connected_cusp_probability_eventually_probability gs ns hgs) hΞ
    nonseparatingLengthIntensity nnrealRationalWindows
    (nnrealRationalWindows_basis nonseparatingLengthIntensity) QL hPPP
  intro d W _ hd
  obtain ⟨B, hB, hW⟩ := finite_windows_common_positive_bound W
  exact windowLaw T hcusp Q A MI D BM gs ns hgs W hd B hB hW

theorem poisson
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (n : ℕ → ℕ) :
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => actualScaledTightPointMeasure Q g (n g)) QL (fun ξ => ξ) := by
  obtain ⟨QL, hPPP⟩ := WP.External.poisson_point_process_exists ℝ≥0 nonseparatingLengthIntensity
  exact ⟨QL, hPPP, vague T hcusp Q A MI D BM
    (fun g => g) n tendsto_id QL hPPP⟩

-- SpectrumPrefixConnectedProbability
theorem prefixFailure (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j)
      {X | ¬ FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))}) atTop (𝓝 0) := by
  by_cases hB0 : B = 0
  · apply tendsto_const_nhds.congr'
    filter_upwards [hgs.eventually_ge_atTop 2] with j hj
    have he : {X : TightSurface G (gs j) 0 (ns j) (fun _ => 0) (fun _ => 0) |
        ¬ FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))} = ∅ := by
      ext X
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_not.mpr (full_prefix_connected_of_nonpos A X _ hj
        (by simp only [hB0, zero_div, le_refl]))
    simp only [he, measure_empty]
  have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
  let : IsLocallyFiniteMeasure tightIntensity :=
    IsLocallyFiniteMeasure.withDensity_ofReal TightConnected.tightIntensityDensity_continuous
  let K := tightIntensity (Icc (0 : ℝ) B)
  have hK : K ≠ ∞ := isCompact_Icc.measure_lt_top.ne
  have hK1 : K + 1 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hK, by simp⟩
  have hgood : Tendsto (fun j => ∫⁻ X,
      (scaledGoodSetCount Q (gs j) 1 (ns j) (fun _ => Icc (0 : ℝ) B) X : ℝ≥0∞)
      ∂TightConnected.connectedCuspProbability G (gs j) (ns j)) atTop (𝓝 K) := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one] using
      allWindows T hcusp Q A MI 1 gs ns hgs
        (fun _ => Icc (0 : ℝ) B) (fun _ => measurableSet_Icc) B hB (fun _ => Subset.rfl)
  have hbad := badProbability T hcusp Q A MI D BM gs ns hgs B hBpos
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ζ hζ
  by_cases hζtop : ζ = ∞
  · simp only [hζtop, le_top, eventually_const]
  have hζp : 0 < ζ.toReal := ENNReal.toReal_pos hζ.ne' hζtop
  have hthird : 0 < ζ.toReal / 3 := by positivity
  obtain ⟨N, hN⟩ := ((prefix_div_nat_succ_tendsto_zero (K + 1) hK1).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr hthird))).exists
  have hsep := TightBad.shifted T Q A hcusp MI
    1 N gs ns hgs B hB
  filter_upwards [hgs.eventually_ge_atTop 2,
    hgood.eventually (gt_mem_nhds (ENNReal.lt_add_right hK one_ne_zero)),
    hbad.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hthird)),
    hsep.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hthird))]
    with j hj hjgood hjbad hjsep
  have htail := (ENNReal.div_le_div_right hjgood.le ((N + 1 : ℕ) : ℝ≥0∞)).trans hN.le
  have hb := full_prefix_failure_measure_le A MI (gs j) (ns j) hj B N
  apply hb.trans ((add_le_add (add_le_add hjbad.le htail) hjsep.le).trans_eq ?_)
  rw [←ENNReal.ofReal_add hthird.le hthird.le,
    ←ENNReal.ofReal_add (by positivity) hthird.le]
  have heq : (ζ.toReal / 3 + ζ.toReal / 3) + ζ.toReal / 3 = ζ.toReal := by ring
  rw [heq, ENNReal.ofReal_toReal hζtop]

theorem connectedProbability (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j)
      {X | FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))}) atTop (𝓝 1) := by
  have hfail := prefixFailure T hcusp Q A MI D BM gs ns hgs B hB
  have hprob := connected_cusp_probability_eventually_probability gs ns hgs (G := G)
  have hlow : Tendsto (fun j => (1 : ℝ≥0∞)-TightConnected.connectedCuspProbability G (gs j) (ns j)
      {X | ¬ FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))}) atTop (𝓝 1) := by
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hfail (Or.inl (by simp))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [hprob] with j hj
    let := hj
    apply tsub_le_iff_right.mpr
    have h := measure_union_le
      {X | FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))}
      {X | ¬ FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))}
      (μ := TightConnected.connectedCuspProbability G (gs j) (ns j))
    have he : ({X : TightSurface G (gs j) 0 (ns j) (fun _ => 0) (fun _ => 0) | FullPrefixConnected
      Q A X (B / tightScale ((ns j : ℝ) / (gs j)))} ∪
        {X | ¬ FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))}) = Set.univ := by
      ext X
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact em _
    simpa only [he, measure_univ] using h
  · filter_upwards [hprob] with j hj
    let := hj
    exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ

theorem fullPrefix (T : TightRegions G)
    (hcusp : Input T) (Q : TightGeodesicGeometry G T H)
    (A : TightMulticurveTopology.{u, v, w, z} G T H Q) (MI : BuddLionsTightIntegration G T H Q A)
    (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j => TightConnected.connectedCuspProbability G (gs j) (ns j)
      {X | ¬ BadConfiguration Q X (B / tightScale ((ns j : ℝ) / (gs j))) ∧
        FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))}) atTop (𝓝 1) := by
  apply (connectedProbability T hcusp Q A MI D BM gs ns hgs B hB).congr'
  apply Eventually.of_forall
  intro j
  have hs : {X : TightSurface G (gs j) 0 (ns j) (fun _ => 0) (fun _ => 0) |
      FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))} =
      {X | ¬ BadConfiguration Q X (B / tightScale ((ns j : ℝ) / (gs j))) ∧
        FullPrefixConnected Q A X (B / tightScale ((ns j : ℝ) / (gs j)))} := by
    ext X
    exact ⟨fun h => ⟨full_prefix_connected_not_bad A X _ h, h⟩, fun h => h.2⟩
  exact congrArg (fun s => TightConnected.connectedCuspProbability G (gs j) (ns j) s) hs

-- TightSpectrum
theorem actualPrefix
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (gs ns : ℕ → ℕ) (hgs : Tendsto gs atTop atTop) (B : ℝ) (hB : 0 ≤ B) :
    Tendsto (fun j => wpProbability G (gs j) (ns j)
      {X | actualTightPrefixGood Q A (gs j) (ns j) B X}) atTop (𝓝 1) := by
  have h := fullPrefix T hcusp Q A MI D BM gs ns hgs B hB
  apply h.congr'
  apply Eventually.of_forall
  intro j
  have mp := TightConnected.connected_cusp_probability_measurePreserving G (gs j) (ns j)
  have he := (tightCuspMeasurableEquiv G (gs j) (ns j)).map_apply
    (μ := TightConnected.connectedCuspProbability G (gs j) (ns j))
    {X | actualTightPrefixGood Q A (gs j) (ns j) B X}
  rw [mp.map_eq] at he
  exact (by simpa only [actualTightPrefixGood, Set.preimage_ofPred_eq,
    MeasurableEquiv.symm_apply_apply] using he.symm)

theorem spectrum
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (n : ℕ → ℕ) :
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun g => actualScaledTightPointMeasure Q g (n g)) QL (fun ξ => ξ) ∧
      ∀ B : ℝ, 0 ≤ B → Tendsto (fun g => wpProbability G g (n g)
        {X | actualTightPrefixGood Q A g (n g) B X}) atTop (𝓝 1) := by
  obtain ⟨QL, hPPP, hLaw⟩ := poisson T hcusp Q A MI D BM n
  exact ⟨QL, hPPP, hLaw, fun B hB => actualPrefix
    T hcusp Q A MI D BM (fun g => g) n tendsto_id B hB⟩


end Fixed

section Mixtures

open WP.BoltzmannWp
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {T : TightRegions G} {H : HyperbolicCurveGeometry.{u, v, w} G}

-- BoltzmannWpMixturePoisson
theorem randomScale
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (xs : ℕ → ℝ) (QL : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hPPP : IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL) :
    LawConverges (fun g => wpMixture G g (xs g))
      (fun g => observable G g (Tight.actualScaledTightPointMeasure Q g)) QL (fun ξ => ξ) := by
  refine lawConverges_wpMixture P G (Tight.actualScaledTightPointMeasure Q)
    (QL : Measure (PointMeasure ℝ≥0)) (fun ξ : PointMeasure ℝ≥0 => ξ) xs ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with g hg n
    exact Tight.aemeasurable_actualScaledTightPointMeasure Q g n hg (BM g n hg)
  · intro gs hgs ns
    exact vague T hcusp Q A MI D BM gs ns hgs QL hPPP

theorem scaledPoisson
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (μs : ℕ → ℝ) (hμ : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical)
    (QL : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hPPP : IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL) :
    LawConverges (fun g => wpMixture G g (parameter (μs g)))
      (fun g => physicalPointMeasure Q g (μs g) (hμ g)) QL (fun ξ => ξ) := by
  have hprob : ∀ᶠ g in atTop, IsProbabilityMeasure (wpMixture G g (parameter (μs g))) := by
    obtain ⟨N, hN⟩ := wpMixture_probability_eventually P G
    filter_upwards [eventually_ge_atTop N] with g hg
    exact hN g hg _
  have hXi : ∀ᶠ g in atTop, AEMeasurable
      (observable G g (Tight.actualScaledTightPointMeasure Q g))
      (wpMixture G g (parameter (μs g))) := by
    filter_upwards [eventually_ge_atTop 2] with g hg
    exact observable_aemeasurable G g _ _ (fun n =>
      Tight.aemeasurable_actualScaledTightPointMeasure Q g n hg (BM g n hg))
  have ha : ∀ᶠ g in atTop, AEMeasurable
      (fun X : Surface G g => scaleRatio g (μs g) (hμ g) X.fst)
      (wpMixture G g (parameter (μs g))) :=
    Eventually.of_forall (fun g => (measurable_scaleRatio G g (μs g) (hμ g)).aemeasurable)
  have he := lawConverges_pointMeasureDilation
    (fun g => wpMixture G g (parameter (μs g)))
    (fun g => observable G g (Tight.actualScaledTightPointMeasure Q g))
    (fun g X => scaleRatio g (μs g) (hμ g) X.fst) QL (fun ξ => ξ)
    hprob hXi ha aemeasurable_id
    (randomScale T hcusp Q A MI D BM (fun g => parameter (μs g)) QL hPPP)
    (scaleRatio_in_probability P G (fun g => g) tendsto_id μs hμ)
  simpa only [observable, physicalPointMeasure_dilation] using he

theorem scaled
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (μs : ℕ → ℝ) (hμ : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical) :
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpMixture G g (parameter (μs g)))
        (fun g => physicalPointMeasure Q g (μs g) (hμ g)) QL (fun ξ => ξ) := by
  obtain ⟨QL, hPPP⟩ := WP.External.poisson_point_process_exists ℝ≥0 nonseparatingLengthIntensity
  exact ⟨QL, hPPP, scaledPoisson T hcusp Q A MI D BM μs hμ QL hPPP⟩

-- BoltzmannWpMixtureUnscaled
theorem unscaledLaw
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (μs : ℕ → ℝ) (hμs : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical)
    (μ : ℝ) (hμ : μ ∈ Ico (0 : ℝ) muCritical) (ht : Tendsto μs atTop (𝓝 μ))
    (QL : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hPPP : IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL) :
    LawConverges (fun g => wpMixture G g (parameter (μs g)))
      (fun g => actualLengthPointMeasure Q g 1 (by norm_num))
      (QL.map (pointMeasureDilation (inversePhysicalScale μ hμ))) (fun ξ => ξ) := by
  let : TopologicalSpace.MetrizableSpace (PointMeasure NNReal) :=
    External.pointMeasure_nnreal_vague_metrizable_secondCountable.1
  let : SecondCountableTopology (PointMeasure NNReal) :=
    External.pointMeasure_nnreal_vague_metrizable_secondCountable.2
  let : MetricSpace (PointMeasure NNReal) :=
    TopologicalSpace.metrizableSpaceMetric (PointMeasure NNReal)
  have hprob : ∀ᶠ g in atTop, IsProbabilityMeasure (wpMixture G g (parameter (μs g))) := by
    obtain ⟨N, hN⟩ := wpMixture_probability_eventually P G
    filter_upwards [eventually_ge_atTop N] with g hg
    exact hN g hg _
  have hXi : ∀ᶠ g in atTop, AEMeasurable (physicalPointMeasure Q g (μs g) (hμs g))
      (wpMixture G g (parameter (μs g))) := by
    filter_upwards [eventually_ge_atTop 2] with g hg
    exact aemeasurable_actualLengthPointMeasure Q g hg (fun n => BM g n hg)
      _ _ _
  have htail : ∀ δ > 0, Tendsto (fun g => (wpMixture G g (parameter (μs g))).real
      {X|δ ≤ dist (inversePhysicalScale (μs g) (hμs g)) (inversePhysicalScale μ hμ)}) atTop (𝓝 0)
        := by
    intro δ hδ
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp (inversePhysicalScale_tendsto hμs hμ ht) δ hδ] with g hg
    have he : {X : Surface G g|δ ≤ dist (inversePhysicalScale (μs g) (hμs g))
        (inversePhysicalScale μ hμ)} = ∅ := by
      ext X
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact not_le.mpr hg
    simp [he]
  have hp := lawConverges_prodMk_const_eventually
    (fun g => wpMixture G g (parameter (μs g)))
    (fun g => physicalPointMeasure Q g (μs g) (hμs g))
    (fun g (_ : Surface G g) => inversePhysicalScale (μs g) (hμs g))
    QL (fun ξ => ξ) (inversePhysicalScale μ hμ) hprob hXi
    (Eventually.of_forall (fun _ => aemeasurable_const)) aemeasurable_id
    (scaledPoisson T hcusp Q A MI D BM μs hμs QL hPPP) htail
  have he := lawConverges_continuous_comp _ _ QL (fun ξ => (ξ, inversePhysicalScale μ hμ))
    (fun p : PointMeasure NNReal×PositiveScale => pointMeasureDilation p.2 p.1)
    (External.pointMeasure_nnreal_dilation_joint_continuous.comp continuous_swap) hp
  have he' : LawConverges (fun g => wpMixture G g (parameter (μs g)))
      (fun g => actualLengthPointMeasure Q g 1 (by norm_num)) QL
      (pointMeasureDilation (inversePhysicalScale μ hμ)) := by
    simpa only [inversePhysicalScale_dilation] using he
  intro f
  have hm : (∫ ξ, f ξ ∂(QL.map (pointMeasureDilation (inversePhysicalScale μ hμ)) : Measure _)) =
      ∫ ξ, f (pointMeasureDilation (inversePhysicalScale μ hμ) ξ) ∂QL :=
    integral_map (pointMeasureDilation_continuous_fixed _).measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  rw [hm]
  exact he' f

-- BoltzmannWpMixtureConsequences
theorem unscaled
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (μs : ℕ → ℝ) (hμs : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical)
    (μ : ℝ) (hμ : μ ∈ Ico (0 : ℝ) muCritical) (ht : Tendsto μs atTop (𝓝 μ)) :
    letI := dilatedTightIntensity_locallyFinite (physicalScale μ) (physicalScale_pos μ hμ)
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 (dilatedTightIntensity (physicalScale μ)) QL ∧
      LawConverges (fun g => wpMixture G g (parameter (μs g)))
        (fun g => actualLengthPointMeasure Q g 1 (by norm_num)) QL (fun ξ => ξ) := by
  obtain ⟨QL, hPPP⟩ := WP.External.poisson_point_process_exists ℝ≥0 nonseparatingLengthIntensity
  have ha := physicalScale_pos μ hμ
  have hscale : (inversePhysicalScale μ hμ).val = Real.toNNReal ((physicalScale μ)⁻¹) := by
    apply NNReal.eq
    rw [inversePhysicalScale_coe, Real.coe_toNNReal _ (inv_pos.mpr ha).le]
  have hmap : nonseparatingLengthIntensity.map (fun x => (inversePhysicalScale μ hμ).val * x) =
      dilatedTightIntensity (physicalScale μ) := by
    simpa only [hscale] using nonseparatingLengthIntensity_map_inverse (physicalScale μ) ha
  let := dilatedTightIntensity_locallyFinite (physicalScale μ) ha
  let : IsFiniteMeasureOnCompacts
      (nonseparatingLengthIntensity.map (fun x => (inversePhysicalScale μ hμ).val * x)) := by
    rw [hmap]
    infer_instance
  refine ⟨QL.map (pointMeasureDilation (inversePhysicalScale μ hμ)), ?_, ?_⟩
  · have hp := poissonLaw_pointMeasureDilation (inversePhysicalScale μ hμ)
      nonseparatingLengthIntensity QL hPPP
    simpa only [hmap] using hp
  · exact unscaledLaw T hcusp Q A MI D BM μs hμs μ hμ ht QL hPPP

theorem boltzmann
    (T : TightRegions G) (hcusp : Input T)
    (Q : TightGeodesicGeometry G T H) (A : TightMulticurveTopology.{u, v, w, z} G T H Q)
    (MI : BuddLionsTightIntegration G T H Q A) (D : BuddLionsTightGeometry G T H Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel G T H Q g n hg)
    (μs : ℕ → ℝ) (hμs : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical) :
    (∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpMixture G g (parameter (μs g)))
        (fun g => physicalPointMeasure Q g (μs g) (hμs g)) QL (fun ξ => ξ)) ∧
    (∀ μ : ℝ, ∀ hμ : μ ∈ Ico (0 : ℝ) muCritical, Tendsto μs atTop (𝓝 μ) →
      letI := dilatedTightIntensity_locallyFinite (physicalScale μ) (physicalScale_pos μ hμ)
      ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLaw ℝ≥0 (dilatedTightIntensity (physicalScale μ)) QL ∧
        LawConverges (fun g => wpMixture G g (parameter (μs g)))
          (fun g => actualLengthPointMeasure Q g 1 (by norm_num)) QL (fun ξ => ξ)) := by
  exact ⟨scaled T hcusp Q A MI D BM μs hμs,
    fun μ hμ ht => unscaled T hcusp Q A MI D BM μs hμs μ hμ ht⟩


end Mixtures

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.BoltzmannWp WP.Tight WP.TightMoments

variable {J : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
    (Q : TightGeodesicGeometry jointGeometry jointTightRegions J)
    (A : TightMulticurveTopology.{0, 0, w, z} jointGeometry jointTightRegions J Q)
    (MI : BuddLionsTightIntegration jointGeometry jointTightRegions J Q A)
    (D : BuddLionsTightGeometry jointGeometry jointTightRegions J Q A)
    (BM : ∀ g n, (hg : 2 ≤ g) → TightGeodesicBorelModel jointGeometry jointTightRegions J Q g n hg)

include MI D BM in
theorem tight_length_spectrum (n : ℕ → ℕ) :
    ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpProbability jointGeometry g (n g))
        (fun g => actualScaledTightPointMeasure Q g (n g)) QL (fun ξ => ξ) ∧
      ∀ B : ℝ, 0 ≤ B → Tendsto (fun g => wpProbability jointGeometry g (n g)
        {X | actualTightPrefixGood Q A g (n g) B X}) atTop (𝓝 1) :=
  spectrum jointTightRegions TightBad.actual Q A MI D BM n

include MI D BM in
theorem tight_boltzmann (μs : ℕ → ℝ) (hμs : ∀ g, μs g ∈ Ico (0 : ℝ) muCritical) :
    (∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QL ∧
      LawConverges (fun g => wpMixture jointGeometry g (parameter (μs g)))
        (fun g => physicalPointMeasure Q g (μs g) (hμs g)) QL (fun ξ => ξ)) ∧
    (∀ μ : ℝ, ∀ hμ : μ ∈ Ico (0 : ℝ) muCritical, Tendsto μs atTop (𝓝 μ) →
      letI := dilatedTightIntensity_locallyFinite (physicalScale μ) (physicalScale_pos μ hμ)
      ∃ QL : ProbabilityMeasure (PointMeasure ℝ≥0),
        IsPoissonPointProcessLaw ℝ≥0 (dilatedTightIntensity (physicalScale μ)) QL ∧
        LawConverges (fun g => wpMixture jointGeometry g (parameter (μs g)))
          (fun g => actualLengthPointMeasure Q g 1 (by norm_num)) QL (fun ξ => ξ)) :=
  boltzmann jointTightRegions TightBad.actual Q A MI D BM μs hμs

end WP.V5.GenuineChildCut.TightSpectrum
end
