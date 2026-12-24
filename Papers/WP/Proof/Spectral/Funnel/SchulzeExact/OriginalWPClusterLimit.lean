import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterExcess
import Papers.WP.Proof.RandomGeometry.ActualJointCriticalConfigurations
import Papers.WP.Proof.Probability.PoissonNullWindows
import Papers.WP.Proof.Probability.PoissonClusterLaplace
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterLaw
import Papers.WP.Proof.Spectral.Funnel.MarkedTwoCusp.MarkedTwoCuspConjugacy
import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLClasses
import Papers.WP.Proof.Local.ActualCutComponentFamily.Marked
import Papers.WP.Proof.Local.WeilPetersson.ActualCofiniteQuotientSource
import Papers.WP.Proof.Critical.OriginalComplex.Cluster

/-! Vague convergence of the decorated WP skeleton and the actual cluster Laplace formula.

The two-cusp kernel counts all primitive unoriented classes with multiplicity. Only positive
waists enter the decoration. Continuity at the Poisson input needs no atom at zero.
The last step for the ambient process is identification of the spectra of the cut pieces. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal CompactlySupported Topology

namespace WP.V5.Spectral.SchulzeExact
open WP.Probability WP.External.PantsCluster
open WP.RandomGeometry WP.External WP.Critical
open WP.Critical.PantsCluster (critical_parent_pair_aemeasurable
  pointMeasure_continuousAt_of_test_pairings)

local instance coreLocallyFinite (s : Waist) :
    IsLocallyFiniteMeasure (originalTwoCuspMeasure s) := by
  rw [(original_two_cusp_core_identification s).2.2.2]
  infer_instance

def originalPairing (f : C_c(ℝ≥0, ℝ)) (s : ℝ≥0) : ℝ :=
  if hs : s ∈ Ioi (0 : ℝ≥0) then
    ∫ x, f x ∂originalTwoCuspMeasure ⟨s, hs⟩ else 0

lemma originalPairing_pos (f : C_c(ℝ≥0, ℝ)) (s : ℝ≥0) (hs : 0 < s) :
    originalPairing f s = ∫ x, f x ∂originalTwoCuspMeasure ⟨s, hs⟩ := by
  simp only [originalPairing, mem_Ioi, dite_eq_left hs]

private lemma test_window (f : C_c(ℝ≥0, ℝ)) : ∃ L, tsupport f ⊆ Iio L := by
  obtain ⟨a, ha⟩ := (show IsCompact (tsupport f) from f.hasCompactSupport).bddAbove
  exact ⟨a + 1, fun x hx => lt_of_le_of_lt (ha hx) (lt_add_one _)⟩

theorem originalPairing_regular (f : C_c(ℝ≥0, ℝ)) :
    Measurable (originalPairing f) ∧ (∀ s, 0 < s → ContinuousAt (originalPairing f) s) ∧
    (∃ C : ℝ, ∀ s, ‖originalPairing f s‖ ≤ C) ∧
    ∃ K, IsCompact K ∧ Function.support (originalPairing f) ⊆ K := by
  obtain ⟨L, hL⟩ := test_window f
  obtain ⟨hc, ⟨C, hC⟩, hz, _⟩ := original_two_cusp_spectrum_continuity f L hL
  let e : Ioi (0 : ℝ≥0) → Waist := fun s => ⟨s.val, s.property⟩
  have he : Continuous e :=
    Continuous.subtype_mk (NNReal.continuous_coe.comp continuous_subtype_val) _
  refine ⟨Measurable.dite (hc.comp he).measurable measurable_const measurableSet_Ioi,
    ?_, ⟨max C 0, ?_⟩, ⟨Iic (2 * L), PoissonCluster.isCompact_nnreal_prefix _, ?_⟩⟩
  · intro s hs
    have hr : Continuous (fun t : Ioi (0 : ℝ≥0) => originalPairing f t.val) := by
      convert hc.comp he using 1
      funext t
      exact originalPairing_pos f t.val t.property
    have ho : ContinuousOn (originalPairing f) (Ioi (0 : ℝ≥0)) :=
      continuousOn_iff_continuous_domRestrict.mpr hr
    exact ho.continuousAt (isOpen_Ioi.mem_nhds hs)
  · intro s
    by_cases hs : 0 < s
    · rw [originalPairing_pos f s hs, Real.norm_eq_abs]
      exact (hC _).trans (le_max_left _ _)
    · simp [originalPairing, hs]
  · intro s hs
    by_contra h
    have ht : 2 * L < s := lt_of_not_ge h
    have hp : 0 < s := lt_of_le_of_lt (by positivity) ht
    apply hs
    rw [originalPairing_pos f s hp]
    exact hz _ (by change 2 * (L : ℝ) ≤ (s : ℝ); exact_mod_cast ht.le)

theorem originalPairing_nonneg (f : C_c(ℝ≥0, ℝ)) (hf : ∀ x, 0 ≤ f x) (s : ℝ≥0) :
    0 ≤ originalPairing f s := by
  unfold originalPairing
  split
  · exact integral_nonneg hf
  · exact le_rfl

private lemma pairing_integrable (f : C_c(ℝ≥0, ℝ)) (ξ : PointMeasure ℝ≥0) :
    Integrable (originalPairing f) ξ.toMeasure := by
  obtain ⟨hm, _, ⟨_, hb⟩, ⟨_, hK, hs⟩⟩ := originalPairing_regular f
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne hm.aestronglyMeasurable
    (Eventually.of_forall hb)

private lemma pairing_nonnegative_integral (ξ : PointMeasure ℝ≥0)
    (f : C_c(ℝ≥0, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂(clusterPointMeasure ξ).toMeasure) = ∫ s, originalPairing f s ∂ξ.toMeasure := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf)
      f.continuous.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (originalPairing_nonneg f hf))
      (originalPairing_regular f).1.aestronglyMeasurable,
    clusterPointMeasure_toMeasure, clusterMeasure,
    PoissonCluster.indexedClusterMeasure_lintegral _ length_measurable ξ.toMeasure
      (fun x => ENNReal.ofReal (f x)) (by fun_prop), ← lintegral_indicator measurableSet_Ioi]
  congr 1
  apply lintegral_congr
  intro s
  by_cases hs : 0 < s
  · rw [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ≥0) from hs), original_cluster_kernel_measure s hs,
      originalPairing_pos f s hs]
    exact (ofReal_integral_eq_lintegral_ofReal f.integrable (Eventually.of_forall hf)).symm
  · simp [Set.indicator, hs, originalPairing]

theorem original_cluster_pairing (ξ : PointMeasure ℝ≥0) (f : C_c(ℝ≥0, ℝ)) :
    (∫ x, f x ∂(clusterPointMeasure ξ).toMeasure) = ∫ s, originalPairing f s ∂ξ.toMeasure := by
  let fp : C_c(ℝ≥0, ℝ) := f ⊔ 0
  let fm : C_c(ℝ≥0, ℝ) := (-f) ⊔ 0
  have hp : ∀ x, 0 ≤ fp x := fun x => le_max_right _ _
  have hm : ∀ x, 0 ≤ fm x := fun x => le_max_right _ _
  have hsplit : f = fp - fm := by
    ext x
    simp only [fp, fm, CompactlySupportedContinuousMap.sub_apply,
      CompactlySupportedContinuousMap.sup_apply, CompactlySupportedContinuousMap.neg_apply,
      CompactlySupportedContinuousMap.zero_apply]
    exact (max_zero_sub_max_neg_zero_eq_self _).symm
  have hs (s : ℝ≥0) : originalPairing (fp - fm) s =
      originalPairing fp s - originalPairing fm s := by
    by_cases h : 0 < s
    · simp only [originalPairing_pos _ s h, CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply]
      rw [integral_sub fp.integrable fm.integrable]
    · simp [originalPairing, h]
  rw [hsplit]
  simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply, hs]
  rw [integral_sub fp.integrable fm.integrable,
    integral_sub (pairing_integrable fp ξ) (pairing_integrable fm ξ),
    pairing_nonnegative_integral ξ fp hp, pairing_nonnegative_integral ξ fm hm]

theorem original_cluster_continuousAt (ξ : PointMeasure ℝ≥0) (hz : ξ.toMeasure {0} = 0) :
    ContinuousAt clusterPointMeasure ξ := by
  apply pointMeasure_continuousAt_of_test_pairings
  intro f
  obtain ⟨hm, hc, hb, hs⟩ := originalPairing_regular f
  have hzero : ∀ᵐ s ∂ξ.toMeasure, s ≠ 0 := by
    apply ae_iff.mpr
    have he : {s : ℝ≥0 | ¬s ≠ 0} = {0} := by ext s; simp
    rwa [he]
  have ha : ∀ᵐ s ∂ξ.toMeasure, ContinuousAt (originalPairing f) s := by
    filter_upwards [hzero] with s h
    exact hc s (pos_iff_ne_zero.mpr h)
  have ht := (compactBorelVaguePairing (originalPairing f) hm hb hs).2 ξ ha
  simpa only [original_cluster_pairing] using ht

theorem original_cluster_laplace (ν μ : Measure ℝ≥0)
    [IsLocallyFiniteMeasure ν] [Measure.Regular ν] [IsLocallyFiniteMeasure μ] [Measure.Regular μ]
    (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0))
    (hN : IsPoissonPointProcessLaw ℝ≥0 ν QN) (hP : IsPoissonPointProcessLaw ℝ≥0 μ QP)
    (f : C_c(ℝ≥0, ℝ)) (hf : ∀ x, 0 ≤ f x) :
    (∫ ξ, PoissonCluster.laplaceObservable (fun x => f x) ξ ∂clusterSuperpositionLaw QN QP) =
      Real.exp (-(∫ x, 1 - Real.exp (-f x) ∂ν) -
        (∫ s, 1 - Real.exp (-originalPairing f s) ∂μ)) := by
  have he (p : PointMeasure ℝ≥0 × PointMeasure ℝ≥0) :
      PoissonCluster.laplaceObservable (fun x => f x) (clusterSuperposition p) =
        PoissonCluster.jointLaplaceObservable (fun x => f x) (originalPairing f) p := by
    simp only [PoissonCluster.laplaceObservable, clusterSuperposition, pointMeasureAdd_integral,
      original_cluster_pairing, PoissonCluster.jointLaplaceObservable, neg_add, sub_eq_add_neg]
  obtain ⟨hm, _, ⟨C, hb⟩, hs⟩ := originalPairing_regular f
  rw [clusterSuperpositionLaw_toMeasure, integral_map clusterSuperposition_measurable.aemeasurable]
  · simp_rw [he]
    apply PoissonCluster.independent_poisson_laplace_formula ℝ≥0 ν μ QN QP hN hP
      (fun x => f x) (originalPairing f) f.continuous.measurable hm hf
      (originalPairing_nonneg f hf) _ _ _ hs
    · exact ⟨‖f.toBoundedContinuousFunction‖,
        fun x => f.toBoundedContinuousFunction.apply_le_norm x⟩
    · exact ⟨C, fun x => (le_abs_self _).trans (hb x)⟩
    · exact ⟨tsupport f, f.hasCompactSupport, subset_tsupport f⟩
  · exact (Real.continuous_exp.comp (pointMeasure_vague_test_continuous f).neg).aestronglyMeasurable

theorem original_cluster_mapping {Ω : ℕ → Type*} [∀ j, MeasurableSpace (Ω j)]
    (μ : (j : ℕ) → Measure (Ω j))
    (X : (j : ℕ) → Ω j → PointMeasure ℝ≥0 × PointMeasure ℝ≥0)
    (QN QP : ProbabilityMeasure (PointMeasure ℝ≥0))
    (ν : Measure ℝ≥0) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
    (hP : IsPoissonPointProcessLaw ℝ≥0 ν QP)
    (hprob : ∀ᶠ j in atTop, IsProbabilityMeasure (μ j))
    (hX : ∀ᶠ j in atTop, AEMeasurable (X j) (μ j))
    (hLaw : LawConverges μ X
      ((QN : Measure (PointMeasure ℝ≥0)).prod (QP : Measure (PointMeasure ℝ≥0))) id) :
    LawConverges μ (fun j ω => clusterSuperposition (X j ω))
      (clusterSuperpositionLaw QN QP) id := by
  let : MetrizableSpace (PointMeasure ℝ≥0) :=
    pointMeasure_nnreal_vague_metrizable_secondCountable.1
  let : SecondCountableTopology (PointMeasure ℝ≥0) :=
    pointMeasure_nnreal_vague_metrizable_secondCountable.2
  have hz := poisson_pointMeasure_no_atom_at ν QP hP 0 (measure_singleton 0)
  have ha : ∀ᵐ p ∂(QN : Measure (PointMeasure ℝ≥0)).prod QP,
      ContinuousAt clusterSuperposition p := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with p hp
    exact pointMeasureAdd_continuous.continuousAt.comp
      (continuousAt_fst.prodMk ((original_cluster_continuousAt p.2 hp).comp continuousAt_snd))
  have ht := almostSureContinuousMapping
    (PointMeasure ℝ≥0 × PointMeasure ℝ≥0) (PointMeasure ℝ≥0) Ω _ μ X
    ((QN : Measure (PointMeasure ℝ≥0)).prod (QP : Measure (PointMeasure ℝ≥0))) id
    clusterSuperposition hprob hX
    measurable_id.aemeasurable clusterSuperposition_measurable ha hLaw
  intro f
  simpa only [clusterSuperpositionLaw_toMeasure, integral_map
    clusterSuperposition_measurable.aemeasurable f.continuous.aestronglyMeasurable, id_eq]
    using ht f

theorem original_decoration_finite_sum {ι : Type*} (s : ι → Waist) :
    clusterMeasure (Measure.sum (fun i => Measure.dirac (Real.toNNReal (s i).val))) =
      Measure.sum (fun i => originalTwoCuspMeasure (s i)) := by
  have hd (t : Waist) :
      clusterMeasure (Measure.dirac (Real.toNNReal t.val)) = originalTwoCuspMeasure t := by
    have ht : 0 < Real.toNNReal t.val := Real.toNNReal_pos.mpr t.property
    unfold clusterMeasure PoissonCluster.indexedClusterMeasure
    simp only [restrict_dirac, Set.mem_Ioi, ht, ite_true, Measure.map_dirac]
    change PoissonCluster.indexedKernelMeasure originalClusterLength (Real.toNNReal t.val) = _
    rw [original_cluster_kernel_measure _ ht]
    apply congrArg originalTwoCuspMeasure
    exact Subtype.ext (Real.coe_toNNReal _ t.property.le)
  have hadd (μ : ι → Measure ℝ≥0) :
      clusterMeasure (Measure.sum μ) = Measure.sum (fun i => clusterMeasure (μ i)) := by
    unfold clusterMeasure PoissonCluster.indexedClusterMeasure
    rw [Measure.restrict_sum _ measurableSet_Ioi]
    simp_rw [Measure.map_sum (length_measurable _).aemeasurable]
    exact Measure.sum_comm _
  rw [hadd]
  simp_rw [hd]

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}

theorem original_decoration_restrict (H : HyperbolicCurveGeometry.{u, v, w} G)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (L K : ℝ≥0) (hK : 2 * L ≤ K) :
    (clusterMeasure (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure).restrict (Iic L) =
      (Measure.sum (fun i : Fin (H.shortPlanar X 2 K).card => originalTwoCuspMeasure
        ⟨H.length (physicalPantsWaistTuple H X K i),
          H.length_pos (physicalPantsWaistTuple H X K i)⟩)).restrict (Iic L) := by
  let ξ := (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure
  have hi : Icc (0 : ℝ≥0) K = Iic K := by ext s; simp
  have he : (clusterMeasure ξ).restrict (Iic L) =
      (clusterMeasure (ξ.restrict (Iic K))).restrict (Iic L) := by
    simpa only [clusterMeasure, hi] using
      PoissonCluster.indexedClusterMeasure_restrict_prefix_eq_compactParent
        originalClusterLength length_measurable ξ L 0 K hK (cluster_kernel_proper L) (by simp)
  dsimp only [ξ] at he
  rw [he, physicalPantsWaistMeasure_restrict_eq_tuple]
  exact congrArg (fun μ : Measure ℝ≥0 => μ.restrict (Iic L)) (original_decoration_finite_sum
    (fun i : Fin (H.shortPlanar X 2 K).card =>
      ⟨H.length (physicalPantsWaistTuple H X K i),
        H.length_pos (physicalPantsWaistTuple H X K i)⟩))

def decoratedSkeleton (T : MulticurveTopology.{u, v, w, z} G H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : PointMeasure ℝ≥0 :=
  clusterSuperposition
    (nonseparatingLengthPointMeasure T X, planarLengthPointMeasure H X 1 (by norm_num) 2)

def PhysicalClusterLaplace (c : ℝ) (Q : ProbabilityMeasure (PointMeasure ℝ≥0)) : Prop :=
  ∀ f : C_c(ℝ≥0, ℝ), (∀ x, 0 ≤ f x) →
    (∫ ξ, PoissonCluster.laplaceObservable (fun x => f x) ξ ∂Q) =
      Real.exp (-(∫ x, 1 - Real.exp (-f x) ∂nonseparatingLengthIntensity) -
        (∫ s, 1 - Real.exp (-originalPairing f s) ∂criticalPantsLengthIntensity c))

theorem decorated_skeleton_limit (T : MulticurveTopology.{u, v, w, z} G H)
    (MI : MirzakhaniIntegration G H T) (c : ℝ) (hc : 0 < c) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c))
    (h : CriticalJointPoissonLimit T n c) :
    ∃ QN QP : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QN ∧
      IsPoissonPointProcessLaw ℝ≥0 (criticalPantsLengthIntensity c) QP ∧
      LawConverges (fun g => wpProbability G g (n g)) (fun _ X => decoratedSkeleton T X)
        (clusterSuperpositionLaw QN QP) id ∧
      PhysicalClusterLaplace c (clusterSuperpositionLaw QN QP) ∧
      PhysicalExcess c (clusterSuperpositionLaw QN QP) := by
  obtain ⟨QN, QP, hN, hP, hLaw⟩ := h
  refine ⟨QN, QP, hN, hP, ?_, original_cluster_laplace _ _ QN QP hN hP,
    original_cluster_overdispersion c hc QN QP hN hP⟩
  exact original_cluster_mapping (fun g => wpProbability G g (n g))
    (fun _ X => (nonseparatingLengthPointMeasure T X,
      planarLengthPointMeasure H X 1 (by norm_num) 2))
    QN QP _ hP (WP.Spectral.wpProbability_eventually_probability P G n
      ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1))
    (Eventually.of_forall (fun g => critical_parent_pair_aemeasurable T MI g (n g))) hLaw
open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

set_option maxHeartbeats 2500000 in
-- The canonical WP family reduces via the actual cohomological comparison.
/-- The actual WP process with each two-cusp waist replaced by its complete physical
spectrum. The full ambient process additionally needs the cut-piece identification. -/
theorem joint_decorated_skeleton_limit (c : ℝ) (hc : 0 < c) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c)) :
    ∃ QN QP : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QN ∧
      IsPoissonPointProcessLaw ℝ≥0 (criticalPantsLengthIntensity c) QP ∧
      LawConverges (fun g => wpProbability (G₀) g (n g)) (fun _ X => decoratedSkeleton T₀ X)
        (clusterSuperpositionLaw QN QP) id ∧
      PhysicalClusterLaplace c (clusterSuperpositionLaw QN QP) ∧
      PhysicalExcess c (clusterSuperpositionLaw QN QP) :=
  decorated_skeleton_limit T₀ μ₀ c hc n hn
    (WP.V5.Task2.ShortCurves.joint_critical_skeleton_without_global_segment c hc n hn)

end WP.V5.Spectral.SchulzeExact

end

/-! The complete spectrum of a two-cusp leaf in an actual finite WP cut.
We mark only that component. The conjugating matrix transports its entire
primitive catalogue, without choosing an ordering of equal lengths. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Spectral.SchulzeExact
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.PantsCluster WP.Critical.PantsCluster
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.MarkedTwoCuspProof WP.V5.Spectral.NativeSLPrimitiveProof
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Local.MarkedReference

set_option maxHeartbeats 2200000 in
-- Both marked group lifts reduce through the same cofinite core.
theorem marked_leaf_spectrum (B : BorderedGeometry.{0, 0})
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    (s : Waist)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 (fun _ : Fin 1 => s.val)))
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ)) :
    intrinsicMeasure B = originalTwoCuspMeasure s := by
  obtain ⟨a, ha, _⟩ := marked_two_cusp_conjugacy R P pants
    (fun _ : Fin 1 => s.val) (fun _ => s.property) ρ
  let Λ := sourceParabolicAtWaist s.val s.property
  let l := literalWaistLift s
  let : IsCancelSMul l.group ℍ := twoParabolicSLGroup_free _
    (source_waist_parameter_gt_two s.val s.property)
  let e := nativePrimitiveSLEquiv (Lambda := Λ) B.curves C a ha l
  have he (i) : Classes.length l.group (e i) = B.curves.length i :=
    nativePrimitiveSLEquiv_length (Lambda := Λ) B.curves C a ha l i
  rw [(original_two_cusp_core_identification s).2.2.2]
  change intrinsicMeasure B = Measure.sum (fun i : Classes.Primitive l.group =>
    Measure.dirac (Real.toNNReal (Classes.length l.group i)))
  rw [← Measure.sum_comp_equiv e]
  simp only [intrinsicMeasure, comp_def, he]

private theorem order_cusp_slots {m b : ℕ} (hm : m = 2) (hb : b = 1) (j : Fin b)
    (x : Fin b → ℝ) (s : ℝ) (hs : x j = s) :
    ∃ e : Fin (m + b) ≃ Fin 3,
      carrierBoundaryLengths 2 (fun _ : Fin 1 => s) ∘ e = Fin.append (fun _ => 0) x := by
  subst m b s
  refine ⟨Equiv.refl _, ?_⟩
  have he : (fun _ : Fin 1 => x j) = x := funext fun i => congrArg x (Subsingleton.elim j i)
  change Fin.append (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 1 => x j) = _
  rw [he]

def HasOriginalLeafSpectrum (B : BorderedGeometry.{0, 0}) (R : BoundaryRealization B) : Prop :=
  HasPantsTopology B → ∀ j : Fin B.boundaries, intrinsicMeasure B =
    originalTwoCuspMeasure ⟨B.curves.length (R.curve j),
      (B.curves.representative (R.curve j)).period_pos⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hf : OrbitSurface.area Δ univ ≠ ⊤)
local notation "B₀" => CompleteFiniteType.completeBorderedGeometry Δ hf

set_option maxHeartbeats 2200000 in
-- Identify the native boundary lengths in the prescribed reference order.
theorem finite_cut_leaf_spectrum (h : DeckRegularity (B₀).surface)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
    (β : Fin (OriginalBD.borderedGeometry Δ F z hz hf hs hd).cusps ≃
      ParabolicCuspClass (pieceGroup Δ F z)) :
    HasOriginalLeafSpectrum (OriginalBD.borderedGeometry Δ F z hz hf hs hd)
      (IntrinsicBoundary.boundaryRealization Δ F z hz hf hs hd) := by
  intro hp j
  obtain ⟨hg, hn, hb⟩ := (finite_cut_recognizes_pants Δ F z hz hf hs hd).mp hp
  let l := CompleteFiniteType.completeBorderedGeometry_originalMatrixLift Δ hf
  let B := OriginalBD.borderedGeometry Δ F z hz hf hs hd
  let bd := IntrinsicBoundary.boundaryRealization Δ F z hz hf hs hd
  let s : Waist := ⟨B.curves.length (bd.curve j), (B.curves.representative (bd.curve j)).period_pos⟩
  obtain ⟨e, he⟩ := order_cusp_slots hn hb j
    (nativeBoundary B₀ rfl h l F hs hd z hz).lengths s.val
    (nativeBoundary_lengths B₀ rfl h l F hs hd z hz j)
  have hr : ReferencePants R P B.genus := by
    change B.genus = 0 at hg
    rw [hg]
    exact pants
  obtain ⟨_, ρ, C, _, _⟩ := exists_native_labelled_marked_point B₀ rfl h l F hs hd z hz
    β R P hr e (carrierBoundaryLengths 2 (fun _ : Fin 1 => s.val)) he
  exact marked_leaf_spectrum B R P pants s ρ C

set_option maxHeartbeats 2200000 in
-- The selected component is presented with global cut indices.
theorem native_leaf_spectrum (h : DeckRegularity (B₀).surface)
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    {n r : ℕ} (β : Fin n ≃ ParabolicCuspClass Δ)
    (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
    (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (E : MulticurveCutData n r) (iso : (cutData Δ κ hi hs hd hf β).Isomorphism E)
    (c : Fin E.components) :
    let Q := (nativeActualCutPieces Δ hf β κ hi hs hd E iso).piece c
    HasOriginalLeafSpectrum Q.model Q.boundary := by
  let F := orderedCut Δ κ
  let v := (componentEquiv Δ κ hi hs hd hf β).symm (iso.vertexEquiv.symm c)
  let hS := orderedCut_simple Δ κ hs
  let hD := orderedCut_disjoint Δ κ hd
  exact finite_cut_leaf_spectrum Δ hf h R P pants F (GlobalFactory.lift Δ F v)
    (GlobalFactory.lift_mem Δ F v) hS hD (GlobalFactory.intrinsicCuspIndex Δ F hS hD hf v)

section

open WP WP.External WP.External.HyperbolicPacking WP.Combinatorics.StableCutData
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicCusps

private def SpectraOfComponents {g n : ℕ}
    (D : CofiniteWPCurveData (actualWPModuli g n (fun _ => 0)) g n) : Prop :=
  ∀ {r : ℕ} (x : actualWPModuli g n (fun _ => 0)) (κ : Fin r → (D.model x).curves.Primitive)
    (hi : Injective κ) (hs : ∀ i, projectedOriginalCurveSimple (D.model x) (κ i))
    (hd : ∀ i j, i ≠ j →
      Disjoint ((D.model x).curves.trace (κ i)) ((D.model x).curves.trace (κ j)))
    (E : MulticurveCutData n r)
    (iso : (D.orderedCut x κ hi hs hd).val.val.Isomorphism E) (c : Fin E.components),
    let Q := (D.realizeCut x κ hi hs hd E iso).piece c
    HasOriginalLeafSpectrum Q.model Q.boundary

set_option maxHeartbeats 1500000 in
-- The fixed-length realization reduces to its chosen native cofinite lift.
private theorem canonical_spectra (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (g n : ℕ) :
    SpectraOfComponents (actualWPCofiniteCurveData g n) := by
  unfold actualWPCofiniteCurveData
  split
  · rename_i st
    intro r x κ hi hs hd E iso c
    let source := exists_actual_WP_stable_curve_source g n st
    let C := source.choose_spec.choose x
    let Γ := cofiniteMarkedImage (source.choose x)
    let : DiscreteTopology C.lift.group := C.discrete
    let : IsCancelSMul C.lift.group ℍ := C.free
    exact native_leaf_spectrum C.lift.group
      (actual_reference_native_finite_area Γ C.lift)
      (actualCofiniteQuotientSource_regularity Γ C) R P pants
      (peripheralCuspClassEquiv Γ.val C.lift C.peripheral) κ hi hs hd E iso c
  · rename_i h
    intro r x
    exact (actualWPModuli_isEmpty_of_not_stable g n (fun _ => 0) h).false x |>.elim

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I h
local notation "T₀" => actualCanonicalWPMulticurveTopology I h

set_option maxHeartbeats 1800000 in
-- Recover the same labelled representative of the actual ordered cut quotient.
theorem actual_canonical_cut_pants_spectrum
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3) (pants : ReferencePants R P 0)
    {g n r : ℕ}
    (o : (T₀).Orbit g n r) (x : actualWPModuli g n (fun _ => 0))
    (κ : Fin r → (H).Primitive g n x) (ho : (T₀).orbitMem o x κ)
    (c : Fin ((T₀).cut o).components) :
    let Q := (actualCanonicalWPCutComponentRealization I h o x κ ho).piece c
    HasOriginalLeafSpectrum Q.model Q.boundary := by
  let hi := (T₀).orbit_injective o x κ ho
  let hs := (T₀).orbit_simple o x κ ho
  let hd := (T₀).orbit_disjoint o x κ ho
  let Q := (actualWPCofiniteCurveData g n).orderedCut x κ hi hs hd
  have hIso : Nonempty (Q.val.val.Isomorphism o.out.val) := by
    obtain ⟨_, _, _, he⟩ := ho
    exact (rawClass_eq_iff Q.val o.out).mp (he.trans (Quotient.out_eq o).symm)
  exact canonical_spectra R P pants g n x κ hi hs hd o.out.val hIso.some c

end

end WP.V5.Spectral.SchulzeExact

end

/-! Critical primitive length spectrum for the joint labelled WP family.
For each test window we partition the primitive catalogue, project the actual embedded
pieces and identify their intrinsic spectra by their marked Fuchsian representations.
The two recording counts give the measurable exceptional set used in the law transfer. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

universe v z
namespace WP.V5.Spectral.SchulzeExact
open WP WP.Probability WP.External WP.Critical WP.Critical.PantsCluster WP.RandomGeometry
open WP.External.PantsCluster WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortBorderedLoopGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.External.ShortBorderedPeripheralGeometry WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration WP.V5.Stage1.NonsimpleArea WP.V5.Stage1
open WP.V5.Stage1.OriginalComplex MeasureTheory Set Filter
open scoped ENNReal NNReal _root_.Topology

section
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, 0} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{0, v, 0, z} G H) {g n : ℕ}
  (X : G.Moduli g n (fun _ => 0)) (K : ℝ≥0)
  (o : T.Orbit g n (H.shortPlanar X 2 K).card)
  (ho : T.orbitMem o X (physicalPantsWaistTuple H X K))
  (C : CutComponentRealization A T o X (physicalPantsWaistTuple H X K) ho)

set_option maxHeartbeats 1600000 in
-- Keep all dependent projections tied to the same catalogued cut.
lemma spectrum_prefix_of_coverage
    (AC : AmbientCurveCompatibility A T)
    (hLeaf : ∀ c, HasOriginalLeafSpectrum (C.piece c).model (C.piece c).boundary)
    (hg : 1 ≤ g)
    (leaf : Fin (H.shortPlanar X 2 K).card → Fin (T.cut o).components)
    (hleaf : ∀ e, PantsLeafData (T.cut o) e (leaf e))
    (hp : ∀ e, HasPantsTopology (C.piece (leaf e)).model)
    (hb : ∀ e, (C.piece (leaf e)).model.boundaries = 1)
    (CB : ∀ e, PrimitiveBoundaryClassics (C.piece (leaf e)).model
      (C.piece (leaf e)).boundary)
    (CL : ∀ e, BorderedLoopStraighteningClassics (C.piece (leaf e)).model
      (C.piece (leaf e)).boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (CP : ∀ e, BorderedPeripheralClassics (C.piece (leaf e)).model
      (C.piece (leaf e)).boundary)
    (j : ∀ e, Fin (C.piece (leaf e)).model.boundaries)
    (L : ℝ≥0) (hK : 2 * L ≤ K)
    (hgood : ¬ HasShortSeparatingNonPants T L X)
    (hnonsimple : ∀ γ : H.Primitive g n X, ¬ H.simple γ → H.length γ ≤ L →
      ∃ e, actualPiecePrimitivePredicate A X (C.piece (leaf e)) γ) :
    (physicalPrimitiveLengthPointMeasure H X).toMeasure.restrict (Iic L) =
      ((nonseparatingLengthPointMeasure T X).toMeasure +
        clusterMeasure
          (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure).restrict (Iic L) := by
  have hκplanar (e : Fin (H.shortPlanar X 2 K).card) :
      ∃ S : Finset (Fin n), H.planarSide (physicalPantsWaistTuple H X K e) = some S := by
    obtain ⟨_, S, hS, _⟩ := (H.mem_shortPlanar X 2 K _).mp
      (physicalPantsWaistTuple_mem H X K e)
    exact ⟨S, hS⟩
  have hcomplete : ∀ γ : H.Primitive g n X, γ ∈ H.shortPlanar X 2 K →
      ∃ e, physicalPantsWaistTuple H X K e = γ := by
    intro γ hγ
    exact (physicalPantsWaistTuple_complete H X K γ).mp hγ
  have hLK : (L : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show L ≤ K by nlinarith [L.2])
  have hcover := actual_pants_cut_coverage_of_nonsimple_coverage A T X C leaf hleaf hb
    L K hLK hcomplete hgood hnonsimple
  have hpart := actual_cut_cluster_unique_partition A T AC X C leaf hg hκplanar
    hp hb CB CL J PC CP j (pantsLeaf_injective (T.cut o) leaf hleaf)
    (actual_pants_leaves_boundary_edges_distinct A T X C leaf hleaf) L hcover
  rw [Measure.restrict_add, original_decoration_restrict H X L K hK, ← Measure.restrict_add]
  apply Measure.ext
  intro B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB, Measure.add_apply,
    Measure.sum_apply _ (hB.inter measurableSet_Iic), tsum_fintype]
  rw [physicalPrimitiveLengthPointMeasure_window_eq_sum H X
    (actualCutClusterAssignment A T X C leaf) L (B ∩ Iic L)
    inter_subset_right hpart (hB.inter measurableSet_Iic), Fintype.sum_option]
  change curveNNLengthMeasure H X 1 (IsNonseparating T) (B ∩ Iic L) +
    (∑ i : Fin (H.shortPlanar X 2 K).card, curveNNLengthMeasure H X 1
      (actualPiecePrimitivePredicate A X (C.piece (leaf i))) (B ∩ Iic L)) = _
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [actualPiecePrimitiveMeasure_eq_projected, projectedPrimitiveMeasure_eq_intrinsic _
    (cutComponent_single_boundary_projection_injective A C (leaf i) (hb i)
      (CB i).trace_injective (CB i).interior_or_boundary),
    hLeaf (leaf i) (hp i) (j i)]
  apply congrArg (fun s => originalTwoCuspMeasure s (B ∩ Iic L))
  exact Subtype.ext (actual_pants_leaf_waist_length A T X C leaf hleaf i (j i))

end

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, 0} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{0, v, 0, z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

def PhysicalLeafSpectra : Prop :=
  ∀ {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components),
    let Q := (Cuts.cut o X κ hκ).piece c
    HasOriginalLeafSpectrum Q.model Q.boundary

section
variable (S : SingleCurvePieceClassics A) (SC : SingleCurveCutCompanionData Cuts S)
include SC

set_option maxHeartbeats 1600000 in
-- The selected leaves and the catalogue share a dependent orbit proof.
lemma spectrum_prefix_of_good_geometry
    (hLeaf : PhysicalLeafSpectra A T AC Cuts)
    (BC : ∀ {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
      (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components),
      PrimitiveBoundaryClassics ((Cuts.cut o X κ hκ).piece c).model
        ((Cuts.cut o X κ hκ).piece c).boundary)
    (LS : ∀ {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
      (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components),
      BorderedLoopStraighteningClassics ((Cuts.cut o X κ hκ).piece c).model
        ((Cuts.cut o X κ hκ).piece c).boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : ∀ {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
      (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components),
      BorderedPeripheralClassics ((Cuts.cut o X κ hκ).piece c).model
        ((Cuts.cut o X κ hκ).piece c).boundary)
    {g n : ℕ} (hg : 2 ≤ g) (L : ℝ≥0) (X : G.Moduli g n (fun _ => 0))
    (hgood : PhysicalSpectrumGeometryGood A T S L X) :
    (physicalPrimitiveLengthPointMeasure H X).toMeasure.restrict (Iic L) =
      ((nonseparatingLengthPointMeasure T X).toMeasure +
        clusterMeasure
          (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure).restrict (Iic L) := by
  classical
  have hg1 : 1 ≤ g := by omega
  have hstable : WP.Stable g n := by unfold WP.Stable; omega
  let K : ℝ≥0 := 2 * L
  have hK : 2 * L ≤ K := le_rfl
  have hno : ¬ HasIntersectingShortPants T (K : ℝ) X := by
    simpa only [K, NNReal.coe_mul, NNReal.coe_ofNat] using hgood.2.1
  obtain ⟨o, ho, _⟩ := physicalPantsWaistTuple_actual_orbit_of_no_bad H X K T hno
  let κ := physicalPantsWaistTuple H X K
  let C := Cuts.cut o X κ ho
  obtain ⟨leaf, _hinj, hleaf⟩ := physicalPantsWaistTuple_actual_cut_leaves H T X K hg1 o ho
  have hp : ∀ e, HasPantsTopology (C.piece (leaf e)).model := fun e =>
    actual_pants_leaf_hasPantsTopology A T AC Cuts o X κ ho e (leaf e) (hleaf e)
  have hb : ∀ e, (C.piece (leaf e)).model.boundaries = 1 := fun e =>
    actual_pants_leaf_one_boundary A T AC Cuts o X κ ho e (leaf e) (hleaf e)
  let j : ∀ e, Fin (C.piece (leaf e)).model.boundaries := fun e => ⟨0, by rw [hb e]; decide⟩
  apply spectrum_prefix_of_coverage A T X K o ho C AC
    (hLeaf o X κ ho) hg1
    leaf hleaf hp hb (fun e => BC o X κ ho (leaf e)) (fun e => LS o X κ ho (leaf e))
    J PC (fun e => PP o X κ ho (leaf e)) j L hK hgood.1
  intro γ hns hlen
  have hh := actual_good_single_pants_leaf_coverage A T AC Cuts S SC hstable hg1 X γ hns
    L hlen (hgood.2.2 hstable γ hns hlen)
    (fun o0 δ hδ c => BC o0 X (fun _ : Fin 1 => δ) hδ c)
    (fun o0 δ hδ c => LS o0 X (fun _ : Fin 1 => δ) hδ c) J PC
    (fun o0 δ hδ c => PP o0 X (fun _ : Fin 1 => δ) hδ c)
    o κ ho leaf hleaf
  apply hh
  intro δ hδ hs
  apply (physicalPantsWaistTuple_complete H X K δ).mp
  apply (H.mem_shortPlanar X 2 K δ).mpr
  exact ⟨by simpa only [K, NNReal.coe_mul, NNReal.coe_ofNat] using hδ, hs⟩

set_option maxHeartbeats 1600000 in
-- The two geometric majorants use the same chosen cut.
lemma spectrum_prefix_of_majorants
    (hLeaf : PhysicalLeafSpectra A T AC Cuts)
    (BC : ∀ {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
      (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components),
      PrimitiveBoundaryClassics ((Cuts.cut o X κ hκ).piece c).model
        ((Cuts.cut o X κ hκ).piece c).boundary)
    (LS : ∀ {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
      (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components),
      BorderedLoopStraighteningClassics ((Cuts.cut o X κ hκ).piece c).model
        ((Cuts.cut o X κ hκ).piece c).boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : ∀ {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
      (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ) (c : Fin (T.cut o).components),
      BorderedPeripheralClassics ((Cuts.cut o X κ hκ).piece c).model
        ((Cuts.cut o X κ hκ).piece c).boundary)
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c))
    (Mns Mint : (L : ℝ≥0) → (g : ℕ) → G.Moduli g (n g) (fun _ => 0) → ℝ≥0∞)
    (hns : ∀ L : ℝ≥0, ∀ᶠ g in atTop, Measurable (Mns L g))
    (hint : ∀ L : ℝ≥0, ∀ᶠ g in atTop, Measurable (Mint L g))
    (hnsdom : ∀ L : ℝ≥0, ∀ᶠ g in atTop, ∀ X, nonsimpleNonPantsCount A S X L ≤ Mns L g X)
    (hintdom : ∀ L : ℝ≥0, ∀ᶠ g in atTop, ∀ X,
      allShortIntersectingSimpleTupleCount T X 2 (2 * (L : ℝ)) ≤ Mint L g X)
    (hnsmean : ∀ L : ℝ≥0, Tendsto (fun g => ∫⁻ X, Mns L g X ∂wpProbability G g (n g)) atTop (𝓝 0))
    (hintmean : ∀ L : ℝ≥0,
      Tendsto (fun g => ∫⁻ X, Mint L g X ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    (∀ L : ℝ≥0, ∀ᶠ g in atTop, MeasurableSet
      (physicalSpectrumComparisonBadSet T L (Mns L g) (Mint L g))) ∧
    (∀ L : ℝ≥0, ∀ᶠ g in atTop, ∀ X,
      X ∉ physicalSpectrumComparisonBadSet T L (Mns L g) (Mint L g) →
      (physicalPrimitiveLengthPointMeasure H X).toMeasure.restrict (Iic L) =
        ((nonseparatingLengthPointMeasure T X).toMeasure +
          clusterMeasure
          (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure).restrict (Iic L)) ∧
    (∀ L : ℝ≥0, Tendsto (fun g => (wpProbability G g (n g)).real
      (physicalSpectrumComparisonBadSet T L (Mns L g) (Mint L g))) atTop (𝓝 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro L
    filter_upwards [hns L, hint L, eventually_ge_atTop (1 : ℕ)] with g hg hi hg1
    exact physicalSpectrumComparisonBadSet_measurable T L MI hg1 hg hi
  · intro L
    filter_upwards [hnsdom L, hintdom L, eventually_ge_atTop (2 : ℕ)] with g hg hi hg2 X hoff
    exact spectrum_prefix_of_good_geometry A T AC Cuts S SC
      hLeaf BC LS J PC PP hg2 L X
      (physicalSpectrumGeometryGood_of_off_bad A T S L hg hi X hoff)
  · intro L
    exact critical_physicalSpectrumComparisonBadSet_probability_real_tendsto_zero
      T L MI n c hc hn (Mns L) (Mint L) (hns L) (hint L) (hnsmean L) (hintmean L)

end

section
include A AC Cuts

set_option maxHeartbeats 1600000 in
-- The companion construction unfolds the ordered cut realization.
theorem spectrum_prefix_comparison
    (hLeaf : PhysicalLeafSpectra A T AC Cuts)
    (MI : MirzakhaniIntegration G H T) (n : ℕ → ℕ) (c : ℝ) (hc : 0 < c)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c)) :
    (∀ L : ℝ≥0, ∀ᶠ g in atTop, MeasurableSet (actualBadSet T (g := g) (n := n g) L)) ∧
    (∀ L : ℝ≥0, ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0), X ∉ actualBadSet T L →
      (physicalPrimitiveLengthPointMeasure H X).toMeasure.restrict (Iic L) =
        ((nonseparatingLengthPointMeasure T X).toMeasure +
          clusterMeasure
          (planarLengthPointMeasure H X 1 (by norm_num) 2).toMeasure).restrict (Iic L)) ∧
    (∀ L : ℝ≥0, Tendsto (fun g =>
      (wpProbability G g (n g)).real (actualBadSet T L)) atTop (𝓝 0)) := by
  let S := originalSingleCurvePieces A T AC
  let SC := original_companions A T AC Cuts
  apply spectrum_prefix_of_majorants A T AC Cuts S SC hLeaf
    (fun {_g _n _k} o X κ hκ q =>
      (WP.Geometry.Classical.bordered_geodesic_classics
        ((Cuts.cut o X κ hκ).piece q).model ((Cuts.cut o X κ hκ).piece q).boundary
        (OriginalIntersections.cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) q)).1)
    (fun {_g _n _k} o X κ hκ q => Classical.choice
      (WP.Geometry.Classical.bordered_geodesic_classics
        ((Cuts.cut o X κ hκ).piece q).model ((Cuts.cut o X κ hκ).piece q).boundary
        (OriginalIntersections.cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) q)).2.1)
    WP.Topology.PlanarJordan.classics WP.Topology.PlanarRegions.classics
    (fun {_g _n _k} o X κ hκ q => Classical.choice
      (WP.Geometry.Classical.bordered_geodesic_classics
        ((Cuts.cut o X κ hκ).piece q).model ((Cuts.cut o X κ hκ).piece q).boundary
        (OriginalIntersections.cut_piece_intrinsicInterior_nonempty (Cuts.cut o X κ hκ) q)).2.2)
    MI n c hc hn
    (fun L _ X => nonsimpleCutMajorant T X L)
    (fun L _ X => OriginalIntersections.majorant T X 2 (2 * (L : ℝ)))
  · intro L
    exact Eventually.of_forall (fun _ => nonsimpleCutMajorant_measurable T MI L)
  · intro L
    exact Eventually.of_forall (fun _ =>
      measurable_const.mul (boundedComplexCutFamilyCount_measurable T MI _ _))
  · intro L
    filter_upwards [eventually_ge_atTop
      (singleRecordingEdgeCap L + Nat.ceil (singleRecordingEulerCap L) + 3),
      eventually_ge_atTop (2 : ℕ)] with g hcap hg2 X
    exact nonsimpleNonPantsCount_le_actual_cut_majorant A T AC X S
      (show WP.Stable g (n g) by unfold WP.Stable; omega) L Cuts SC hcap
  · intro L
    filter_upwards [eventually_ge_atTop (OriginalIntersections.cutCap 2 (2 * (L : ℝ)) +
      Nat.ceil (OriginalIntersections.eulerCap 2 (2 * (L : ℝ))) + 3)] with g hg X
    exact OriginalIntersections.count_le_majorant A T AC Cuts
      WP.Geometry.Classical.bordered_geodesic_classics X 2 (2 * (L : ℝ)) hg
  · intro L
    exact critical_nonsimpleCutMajorant_tendsto_zero T MI L L.2 n c hc hn
  · intro L
    exact intersecting_majorant_mean_zero T MI 2 (2 * (L : ℝ)) (by positivity) n c hc hn


set_option maxHeartbeats 1600000 in
-- Compare the two maps on the same sequence of actual moduli spaces.
theorem ambient_critical_cluster (hLeaf : PhysicalLeafSpectra A T AC Cuts)
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (c : ℝ) (hc : 0 < c) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c)) :
    ∃ QN QP : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QN ∧
      IsPoissonPointProcessLaw ℝ≥0 (criticalPantsLengthIntensity c) QP ∧
      LawConverges (fun g => wpProbability G g (n g))
        (fun _ X => physicalPrimitiveLengthPointMeasure H X) (clusterSuperpositionLaw QN QP) id ∧
      PhysicalClusterLaplace c (clusterSuperpositionLaw QN QP) ∧
      PhysicalExcess c (clusterSuperpositionLaw QN QP) := by
  obtain ⟨QN, QP, hN, hP, hmodel, hlap, hexcess⟩ :=
    decorated_skeleton_limit T MI c hc n hn
      (WP.V5.Task2.ShortCurves.critical_skeleton_without_global_segment A T AC Cuts MI RG c hc n hn)
  obtain ⟨hA, hprefix, hbad⟩ := spectrum_prefix_comparison A T AC Cuts hLeaf MI n c hc hn
  refine ⟨QN, QP, hN, hP, ?_, hlap, hexcess⟩
  apply lawConverges_of_prefix_eq_off_bad_events
    WP.Probability.pointMeasureLaplaceConvergence_proved
    (fun g => wpProbability G g (n g))
    (fun _ X => physicalPrimitiveLengthPointMeasure H X)
    (fun _ X => decoratedSkeleton T X) (clusterSuperpositionLaw QN QP) id
    (WP.Spectral.wpProbability_eventually_probability P G n
      ((surviving_critical_cusps_tendsto n c hc hn).eventually_ge_atTop 1))
    _ _ measurable_id.aemeasurable (fun L g => actualBadSet T (g := g) (n := n g) L)
    hA _ hbad hmodel
  · filter_upwards [] with g
    exact physicalPrimitiveLengthPointMeasure_aemeasurable H (wpProbability G g (n g))
  · filter_upwards [] with g
    exact clusterSuperposition_measurable.comp_aemeasurable
      (critical_parent_pair_aemeasurable T MI g (n g))
  · intro L
    filter_upwards [hprefix L] with g hg X hX
    exact hg X hX

end

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

set_option maxHeartbeats 2800000 in
-- Reduce the labelled cohomological WP realization and canonical cut together.
/-- Critical primitive length spectrum, joint WP model, with the full two-cusp
primitive kernel, the Laplace functional, and a strict excess-variance window. -/
theorem joint_critical_primitive_length_spectrum (c : ℝ) (hc : 0 < c) (n : ℕ → ℕ)
    (hn : Tendsto (fun g : ℕ => (n g : ℝ) / Real.sqrt g) atTop (𝓝 c)) :
    ∃ QN QP : ProbabilityMeasure (PointMeasure ℝ≥0),
      IsPoissonPointProcessLaw ℝ≥0 nonseparatingLengthIntensity QN ∧
      IsPoissonPointProcessLaw ℝ≥0 (criticalPantsLengthIntensity c) QP ∧
      LawConverges (fun g => wpProbability (G₀) g (n g))
        (fun _ X => physicalPrimitiveLengthPointMeasure (H₀) X) (clusterSuperpositionLaw QN QP) id ∧
      PhysicalClusterLaplace c (clusterSuperpositionLaw QN QP) ∧
      PhysicalExcess c (clusterSuperpositionLaw QN QP) := by
  apply ambient_critical_cluster A₀ T₀ AC₀ K₀ _ μ₀ R₀ c hc n hn
  let Src := (W₀).typeData 0 3 (by decide)
  intro g m k o x κ ho i
  exact actual_canonical_cut_pants_spectrum I₀ h₀ Src.reference Src.referencePeripheral Src.pants
    o x κ ho i

end WP.V5.Spectral.SchulzeExact

end
