import Papers.WP.Proof.Geometry.CompleteFinitePointedGPClass
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualRootedGP
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereAreaTimeSource
import Papers.WP.Proof.Local.BallBorel.ParametricCompactImage

/-! Borel global GP of the original untrimmed finite area-rooted sphere.
Fixed upstairs compact exhaustions carry their exact restrictions of the
normalized Dirichlet area and retain the same marked physical point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
open Set Filter Metric MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology NNReal ENNReal UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Brownian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel WP.V5.Stage1

local instance rawGPLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance rawGPLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

private abbrev rawExhaustBall (r : ℝ≥0) : Set ℍ := closedBall UpperHalfPlane.I (r : ℝ)

private abbrev RawExhaustDomain (r : ℝ≥0) := rawExhaustBall r ⊕ rawExhaustBall r

local instance rawExhaustBallCompact (r : ℝ≥0) : CompactSpace (rawExhaustBall r) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)

local instance rawExhaustBallNonempty (r : ℝ≥0) : Nonempty (rawExhaustBall r) :=
  ⟨⟨UpperHalfPlane.I,mem_closedBall_self (NNReal.coe_nonneg r)⟩⟩

local instance rawExhaustDomainMetric (r : ℝ≥0) : MetricSpace (RawExhaustDomain r) := Metric.metricSpaceSum

local instance rawExhaustDomainMeasurable (r : ℝ≥0) : MeasurableSpace (RawExhaustDomain r) := borel _

local instance rawExhaustDomainBorel (r : ℝ≥0) : BorelSpace (RawExhaustDomain r) := ⟨rfl⟩

private theorem measurable_rawExhaust_inl (r : ℝ≥0) :
    Measurable (Sum.inl : rawExhaustBall r → RawExhaustDomain r) := continuous_inl.measurable

private def rawExhaustRoot (r : ℝ≥0) : RawExhaustDomain r := Sum.inr ⟨UpperHalfPlane.I,mem_closedBall_self (NNReal.coe_nonneg r)⟩

private def rawExhaustDomainMeasure (Γ : CofiniteSurfaceGroup) (r : ℝ≥0) : Measure (RawExhaustDomain r) :=
  ((fullAreaUpstairsKernel Γ).comap (Subtype.val : rawExhaustBall r → ℍ)).map Sum.inl

private theorem rawExhaustDomainMeasure_univ (Γ : CofiniteSurfaceGroup) (r : ℝ≥0) :
    rawExhaustDomainMeasure Γ r univ = fullAreaUpstairsKernel Γ (rawExhaustBall r) := by
  rw [rawExhaustDomainMeasure,Measure.map_apply (measurable_rawExhaust_inl r) MeasurableSet.univ,preimage_univ,
    comap_subtype_coe_apply isClosed_closedBall.measurableSet,image_univ,Subtype.range_coe]

local instance rawExhaustDomainMeasure_finite (Γ : CofiniteSurfaceGroup) (r : ℝ≥0) :
    IsFiniteMeasure (rawExhaustDomainMeasure Γ r) :=
  ⟨(rawExhaustDomainMeasure_univ Γ r).trans_lt (measure_lt_top _ _)⟩

private theorem measurable_rawExhaustDomainMeasure {A : Type*} [MeasurableSpace A]
    (Γ : A → CofiniteSurfaceGroup) (hΓ : Measurable Γ) (r : ℝ≥0) :
    Measurable (fun a => rawExhaustDomainMeasure (Γ a) r) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have hB : MeasurableSet (rawExhaustBall r) := isClosed_closedBall.measurableSet
  have hImage : MeasurableSet ((Subtype.val : rawExhaustBall r → ℍ) '' (Sum.inl ⁻¹' s)) :=
    (MeasurableEmbedding.subtype_coe hB).measurableSet_image.mpr (measurable_rawExhaust_inl r hs)
  simp_rw [rawExhaustDomainMeasure,Measure.map_apply (measurable_rawExhaust_inl r) hs,comap_subtype_coe_apply hB]
  exact (fullAreaUpstairsKernel.measurable_coe hImage).comp hΓ

private def rawExhaustMap (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (z : ℍ) (r : ℝ≥0) : RawExhaustDomain r → OrbitSurface l.group :=
  Sum.elim (fun x => OrbitSurface.projection l.group x.val) (fun _ => OrbitSurface.projection l.group z)

private theorem continuous_rawExhaustMap (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (z : ℍ) (r : ℝ≥0) : Continuous (rawExhaustMap Γ l z r) :=
  continuous_sum_dom.mpr ⟨(OrbitSurface.continuous_projection l.group).comp continuous_subtype_val,continuous_const⟩

private def rawExhaustCompactMap (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (z : ℍ) (r : ℝ≥0) : RawExhaustDomain r → range (rawExhaustMap Γ l z r) :=
  fun x => ⟨rawExhaustMap Γ l z r x,mem_range_self x⟩

private theorem continuous_rawExhaustCompactMap (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (z : ℍ) (r : ℝ≥0) : Continuous (rawExhaustCompactMap Γ l z r) :=
  (continuous_rawExhaustMap Γ l z r).subtype_mk _

private def originalRawExhaustCompact (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (z : ℍ) (r : ℝ≥0) : CompactPointedMeasured where
  Carrier := range (rawExhaustMap Γ l z r)
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := rawExhaustCompactMap Γ l z r (rawExhaustRoot r)
  measure := (rawExhaustDomainMeasure Γ r).map (rawExhaustCompactMap Γ l z r)
  compact := isCompact_iff_compactSpace.mp (isCompact_range (continuous_rawExhaustMap Γ l z r))
  finite := Measure.isFiniteMeasure_map _ _

private theorem measurable_originalRawExhaustCompact {A : Type} [MeasurableSpace A]
    (Γ : A → CofiniteSurfaceGroup) (hΓ : Measurable Γ) (l : ∀ a, SL2Lift (Deck (Γ a).val))
    (z : A → ℍ) (hz : Measurable z) (r : ℝ≥0) :
    Measurable (fun a => toCompactGHP (originalRawExhaustCompact (Γ a) (l a) (z a) r)) := by
  refine measurable_compactImageGHP (rawExhaustRoot r)
    (fun a => originalRawExhaustCompact (Γ a) (l a) (z a) r)
    (fun a => rawExhaustCompactMap (Γ a) (l a) (z a) r)
    (fun a => by
      change Continuous (rawExhaustCompactMap (Γ a) (l a) (z a) r)
      exact continuous_rawExhaustCompactMap (Γ a) (l a) (z a) r) ?_ (fun _ => rfl)
    (fun a => rawExhaustDomainMeasure (Γ a) r) (measurable_rawExhaustDomainMeasure Γ hΓ r)
    (fun _ => inferInstance) (fun _ => rfl) ?_
  · intro a x
    obtain ⟨w,hw⟩ := x.property
    exact ⟨w,Subtype.ext hw⟩
  · intro x y
    let W (q : RawExhaustDomain r) (a : A) : ℍ := Sum.elim Subtype.val (fun _ => z a) q
    have hW (q : RawExhaustDomain r) : Measurable (W q) := by
      cases q
      · exact measurable_const
      · exact hz
    have he (a : A) : dist (rawExhaustCompactMap (Γ a) (l a) (z a) r x)
        (rawExhaustCompactMap (Γ a) (l a) (z a) r y) = orbitDistance (Γ a).val (W x a) (W y a) := by
      have hq (w : RawExhaustDomain r) : rawExhaustMap (Γ a) (l a) (z a) r w =
          OrbitSurface.projection (l a).group (W w a) := by cases w <;> rfl
      change dist (rawExhaustMap (Γ a) (l a) (z a) r x) (rawExhaustMap (Γ a) (l a) (z a) r y) = _
      rw [hq x,hq y]
      change Metric.infDist (W x a) (MulAction.orbit (l a).group (W y a)) = _
      rw [WP.V5.Task2.CriticalMoving.Joint.lift_orbit (Γ a).val (l a)]
      rfl
    exact (funext he).symm ▸ measurable_orbitDistance_of_measurable
      (measurable_subtype_coe.comp hΓ) (hW x) (hW y)

/-- The literal untrimmed finite scaled quotient with all of its normalized
area, represented in the global complete finite GP class. -/
def originalSphereCompleteFiniteGP (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (z : ℍ) (s : ℝ) (hs : 0 < s) : CompleteFinitePointed where
  point := originalSphereScaledFullPointedMeasured l.group (OrbitSurface.projection l.group z) s hs
  complete := by
    let X := originalSphereScaledFullPointedMeasured l.group (OrbitSurface.projection l.group z) s hs
    let _ : ProperSpace X := by
      change @ProperSpace (OrbitSurface l.group) (positiveScaledMetric s hs).toPseudoMetricSpace
      exact positiveScaledMetric_proper s hs
    exact inferInstanceAs (CompleteSpace X)
  finite := by
    change IsFiniteMeasure ((OrbitSurface.area l.group univ)⁻¹ • OrbitSurface.area l.group)
    rw [← fullAreaUpstairsKernel_map_lift_projection Γ l]
    exact Measure.isFiniteMeasure_map _ _

private theorem originalRawExhaustCompact_compare (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
    (z : ℍ) (s : ℝ) (hs : 0 < s) (r : ℝ≥0) :
    let W := originalRawExhaustCompact Γ l z r
    let Y := scaleCompact W s hs 1
    dist (toCompleteFiniteGP (compactCompleteFinitePointed Y))
      (toCompleteFiniteGP (originalSphereCompleteFiniteGP Γ l z s hs)) ≤
      (1 - fullAreaUpstairsKernel Γ (rawExhaustBall r)).toReal := by
  intro W Y
  let X := originalSphereCompleteFiniteGP Γ l z s hs
  let Z := compactCompleteFinitePointed Y
  let i : Z.point → X.point := Subtype.val
  have hi : Isometry i := Isometry.of_dist_eq (fun _ _ => rfl)
  let π := OrbitSurface.projection l.group
  have hπ : Measurable π := OrbitSurface.measurable_projection _
  let up := fullAreaUpstairsKernel Γ
  let B := rawExhaustBall r
  have hMap : Z.point.measure.map i = (up.restrict B).map π := by
    let j : B → ℍ := Subtype.val
    let p := rawExhaustCompactMap Γ l z r
    have hp : Measurable p := (continuous_rawExhaustCompactMap Γ l z r).measurable
    change ((1 : ℝ≥0∞) • (rawExhaustDomainMeasure Γ r).map p).map i = _
    rw [one_smul,Measure.map_map hi.continuous.measurable hp,rawExhaustDomainMeasure,
      Measure.map_map (hi.continuous.measurable.comp hp) (measurable_rawExhaust_inl r)]
    change (up.comap j).map (π ∘ j) = _
    rw [← Measure.map_map hπ measurable_subtype_coe,map_comap_subtype_coe isClosed_closedBall.measurableSet]
  have hFull : X.point.measure = up.map π := (fullAreaUpstairsKernel_map_lift_projection Γ l).symm
  have hDom : Z.point.measure.map i ≤ X.point.measure := by
    rw [hMap,hFull]
    exact Measure.map_mono Measure.restrict_le_self hπ
  have hFullMass : (up.map π) univ = 1 := by
    rw [Measure.map_apply hπ MeasurableSet.univ,preimage_univ]
    exact measure_univ (μ := fullAreaUpstairsKernel Γ)
  have hX : X.point.measure univ = 1 :=
    (congrArg (fun μ : Measure (OrbitSurface l.group) => μ univ) hFull).trans hFullMass
  have hY : Z.point.measure univ = up B := by
    have hRm : ((up.restrict B).map π) univ = up B := by
      rw [Measure.map_apply hπ MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    have hiMass : (Z.point.measure.map i) univ = Z.point.measure univ :=
      Measure.map_apply hi.continuous.measurable MeasurableSet.univ
    exact hiMass.symm.trans ((congrArg (fun μ : Measure (OrbitSurface l.group) => μ univ) hMap).trans hRm)
  change compactGP Z.point X.point ≤ _
  rw [complete_finite_pointed_gp_symm Z.point X.point]
  exact (complete_finite_gp_le_of_dominated_inclusion X.point Z.point i hi rfl hDom).trans_eq (by rw [hX,hY])

/-- The original untrimmed finite sphere has a measurable global GP class.
The approximation keeps the same physical root at every level, even
when its selected lift lies outside the current compact exhaustion. -/
theorem measurable_originalSphereCompleteFiniteGP {A : Type} [MeasurableSpace A]
    (Γ : A → CofiniteSurfaceGroup) (hΓ : Measurable Γ) (l : ∀ a, SL2Lift (Deck (Γ a).val))
    (z : A → ℍ) (hz : Measurable z) (s : ℝ) (hs : 0 < s) :
    Measurable (fun a => toCompleteFiniteGP (originalSphereCompleteFiniteGP (Γ a) (l a) (z a) s hs)) := by
  let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
  let F (n : ℕ) (a : A) := compactToCompleteFiniteGP
    (compactGHPRescale s hs 1 (toCompactGHP (originalRawExhaustCompact (Γ a) (l a) (z a) (n : ℝ≥0))))
  have hF (n : ℕ) : Measurable (F n) := measurable_compactToCompleteFiniteGP.comp
    ((compact_ghp_rescale_lipschitz s hs 1).continuous.measurable.comp
      (measurable_originalRawExhaustCompact Γ hΓ l z hz (n : ℝ≥0)))
  apply measurable_of_tendsto_metrizable (f := F) hF
  rw [tendsto_pi_nhds]
  intro a
  let up := fullAreaUpstairsKernel (Γ a)
  let B (n : ℕ) := rawExhaustBall (n : ℝ≥0)
  have hMono : Monotone B := fun _ _ h => closedBall_subset_closedBall (by exact_mod_cast h)
  have hCover : (⋃ n, B n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_ge (dist x UpperHalfPlane.I)
    exact mem_iUnion.mpr ⟨n,mem_closedBall.mpr hn⟩
  have hMass : Tendsto (fun n => up (B n)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := up) hMono
    change Tendsto (fun n => up (B n)) atTop (𝓝 (up (⋃ n, B n))) at h
    rw [hCover] at h
    exact (measure_univ (μ := fullAreaUpstairsKernel (Γ a))) ▸ h
  have hLoss : Tendsto (fun n => (1 - up (B n)).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hMass
    change Tendsto (fun n => (up (B n)).toReal) atTop (𝓝 (1 : ℝ≥0∞).toReal) at h
    have hm : Tendsto (fun n => (up (B n)).toReal) atTop (𝓝 1) := by simpa only [ENNReal.toReal_one] using h
    have hConst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hS : Tendsto (fun n => (1 : ℝ) - (up (B n)).toReal) atTop (𝓝 0) := by
      simpa only [sub_self] using hConst.sub hm
    refine hS.congr fun n => ?_
    have hle : up (B n) ≤ 1 := (measure_mono (subset_univ _)).trans_eq
      (measure_univ (μ := fullAreaUpstairsKernel (Γ a)))
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top).symm
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLoss (fun _ => dist_nonneg)
    (fun n => originalRawExhaustCompact_compare (Γ a) (l a) (z a) s hs (n : ℝ≥0))

private theorem global_gp_law_of_coupled_distance
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X Y : ∀ n, Ω n → CompleteFiniteGP)
    (hX : ∀ n, Measurable (X n)) (hY : ∀ n, Measurable (Y n))
    (ν : ProbabilityMeasure CompleteFiniteGP) (hLaw : ∀ n, (P n).map (Y n) = ν.toMeasure)
    (hDist : ∀ ε > 0, Tendsto (fun n => P n {w | ε < dist (X n w) (Y n w)}) atTop (𝓝 0)) :
    let U (n : ℕ) : ProbabilityMeasure CompleteFiniteGP :=
      ⟨(P n).map (X n), (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
    Tendsto U atTop (𝓝 ν) := by
  intro U
  have hLP : Tendsto (fun n => levyProkhorovDist (U n).toMeasure ν.toMeasure) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun c hc => Eventually.of_forall fun n => hc.trans_le ENNReal.toReal_nonneg,?_⟩
    intro ε hε
    let δ := ε/2
    have hδ : 0<δ := half_pos hε
    filter_upwards [(hDist δ hδ).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hδ))] with n hn
    refine lt_of_le_of_lt (b:=δ) ?_ (half_lt_self hε)
    apply levyProkhorovDist_le_of_forall_le _ _ hδ.le
    intro t S ht hS
    change (P n).map (X n) S ≤ ν.toMeasure (thickening t S)+ENNReal.ofReal t
    rw [← hLaw n,Measure.map_apply (hX n) hS,
      Measure.map_apply (hY n) isOpen_thickening.measurableSet]
    let B := {w : Ω n | δ < dist (X n w) (Y n w)}
    have hSub : (X n) ⁻¹' S ⊆ (Y n) ⁻¹' thickening t S ∪ B := by
      intro w hw
      by_cases h : w ∈ B
      · exact Or.inr h
      · exact Or.inl (mem_thickening_iff.mpr ⟨X n w,hw,
          (dist_comm (Y n w) (X n w)).trans_lt ((le_of_not_gt h).trans_lt ht)⟩)
    exact (measure_mono hSub).trans ((measure_union_le _ _).trans
      (add_le_add_right (hn.le.trans (ENNReal.ofReal_le_ofReal ht.le)) _))
  have hT : Tendsto (fun n => LevyProkhorov.ofMeasure (U n)) atTop
      (𝓝 (LevyProkhorov.ofMeasure ν)) := tendsto_iff_dist_tendsto_zero.mpr hLP
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hT

open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding

/-- With the exact same-sample global GP error, the original untrimmed
full-area WP laws converge weakly in the global pointed GP class. -/
theorem original_finite_sphere_global_gp_law_of_coupled_error
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Γ : ∀ n, Ω n → CofiniteSurfaceGroup) (hΓ : ∀ n, Measurable (Γ n))
    (l : ∀ n w, SL2Lift (Deck (Γ n w).val))
    (root : ∀ n, Ω n → ℍ) (hRoot : ∀ n, Measurable (root n))
    (S : ProbabilityMeasure (LifetimeLabelPaths × I))
    (code : ∀ n, Ω n → LifetimeLabelPaths × I) (hCode : ∀ n, Measurable (code n))
    (hSource : ∀ n, (P n).map (code n) = S.toMeasure) :
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X n w := originalSphereCompleteFiniteGP (Γ n w) (l n w) (root n w) (s n) (hs n)
    let Y (p : LifetimeLabelPaths × I) := compactCompleteFinitePointed
      (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < compactGP (X n w).point (Y (code n w)).point}) atTop (𝓝 0)) →
    ∃ hX : ∀ n, Measurable (fun w => toCompleteFiniteGP (X n w)),
      let U (n : ℕ) : ProbabilityMeasure CompleteFiniteGP :=
        ⟨(P n).map (fun w => toCompleteFiniteGP (X n w)),
          (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
      Tendsto U atTop (𝓝 (S.map (fun p => toCompleteFiniteGP (Y p)))) := by
  intro s hs X Y hError
  have hX n : Measurable (fun w => toCompleteFiniteGP (X n w)) :=
    measurable_originalSphereCompleteFiniteGP (Γ n) (hΓ n) (l n) (root n) (hRoot n) (s n) (hs n)
  have hY : Measurable (fun p => toCompleteFiniteGP (Y p)) :=
    measurable_compactToCompleteFiniteGP.comp (measurable_originalMeasuredSphereLimitAt cWP actual_cWP_pos)
  let G : LifetimeLabelPaths × I → CompleteFiniteGP := fun p => toCompleteFiniteGP (Y p)
  have hL n : (P n).map (G ∘ code n) = (S.map G).toMeasure := by
    rw [← Measure.map_map hY (hCode n),hSource]
    exact (ProbabilityMeasure.toMeasure_map S).symm
  exact ⟨hX, global_gp_law_of_coupled_distance P _ _ hX (fun n => hY.comp (hCode n)) _ hL hError⟩

end WP.V5.Brownian
