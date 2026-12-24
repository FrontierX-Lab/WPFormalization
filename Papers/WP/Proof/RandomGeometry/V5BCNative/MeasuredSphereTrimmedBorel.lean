import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualAreaTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedSupportLaws
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginalAreaBallReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.IntermediateWPCoupling

/-! The finite whole trimmed WP sphere and its original normalized
(Y.13) readout have Borel compact classes. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal Topology unitInterval

namespace WP.V5.Brownian
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper
open WP.V5.Spectral.ActualFilledNormal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [Fintype (ParabolicCuspClass Γ)]

/-- The original whole finite clipping map is the same canonical map
used in the Borel projected-window construction. -/
theorem original_sphere_unit_projector_canonical :
    IsUnitCuspProjector Γ (originalSphereUnitCuspProjection Γ) := by
  let H := actual_complete_unit_cusp_framed_displacement_tail Γ
  obtain ⟨hClass,hFrame,_,hVert,hId,hRange,_,_,_,_⟩ := H.choose_spec.choose_spec.choose_spec
  exact actual_unit_cusp_projector_spec Γ H.choose H.choose_spec.choose
    (originalSphereUnitCuspProjection Γ) hClass hFrame hVert hId hRange

/-- The original whole clipped carrier with absolute old area pushed
through the original vertical projection. -/
def originalSphereAbsoluteTrimPointedMeasured
    (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤) : CompactPointedMeasured where
  Carrier := originalSphereTrimCarrier Γ o
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨o,Or.inr rfl⟩
  measure := ((OrbitSurface.area Γ).map (originalSphereUnitCuspProjection Γ)).comap Subtype.val
  compact := (originalSphereTrimPointedMeasured Γ o hArea).compact
  finite := by
    let _ : IsFiniteMeasure (OrbitSurface.area Γ) := ⟨lt_top_iff_ne_top.mpr hArea⟩
    let K := originalSphereTrimCarrier Γ o
    have hK : IsClosed K :=
      (original_sphere_retained_isCompact Γ hArea).isClosed.union isClosed_singleton
    constructor
    rw [comap_subtype_coe_apply hK.measurableSet]
    exact measure_lt_top _ _

/-- For a ball containing the whole actual trimmed surface, the
physical projected window is exactly the original whole compact
carrier and carries its same unnormalized area. -/
theorem originalSphere_absolute_trim_eq_projected_window
    (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤)
    (T : OrbitSurface Γ → OrbitSurface Γ) (hCan : IsUnitCuspProjector Γ T)
    (hClosed : IsClosed (range T)) (hLocal : IsLocallyFiniteMeasure ((OrbitSurface.area Γ).map T))
    (R : ℝ≥0) (hR : originalSphereTrimCarrier Γ o ⊆ closedBall o (R : ℝ)) :
    toCompactGHP (compactProjectedUnitWindow Γ T hClosed hLocal o R) =
      toCompactGHP (originalSphereAbsoluteTrimPointedMeasured Γ o hArea) := by
  have h := actual_unit_cusp_projector_unique Γ T _ hCan (original_sphere_unit_projector_canonical Γ)
  subst T
  let T := originalSphereUnitCuspProjection Γ
  let K := originalSphereTrimCarrier Γ o
  let J := closedBall o (R : ℝ) ∩ K
  let X := compactProjectedUnitWindow Γ T hClosed hLocal o R
  let Y := originalSphereAbsoluteTrimPointedMeasured Γ o hArea
  let μ := (OrbitSurface.area Γ).map T
  let e : J ≃ᵢ K := {
    toFun := fun x => ⟨x.val,x.property.2⟩
    invFun := fun y => ⟨y.val,hR y.property,y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    isometry_toFun := Isometry.of_dist_eq (fun _ _ => rfl)
  }
  let i : J → OrbitSurface Γ := Subtype.val
  let j : K → OrbitSurface Γ := Subtype.val
  have hK : IsClosed K := hClosed.union isClosed_singleton
  have hJ : IsClosed J := isClosed_closedBall.inter hK
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hK.measurableSet
  have hMeasure : (μ.comap i).map e = μ.comap j := by
    apply hj.map_injective
    rw [Measure.map_map hj.measurable e.continuous.measurable]
    change (μ.comap i).map i = (μ.comap j).map j
    rw [map_comap_subtype_coe hJ.measurableSet,map_comap_subtype_coe hK.measurableSet]
    congr 1
    exact inter_eq_right.mpr hR
  exact Quot.sound ⟨e,rfl,hMeasure⟩

/-- Scaling the unnormalized physical projected measure by reciprocal
total area gives exactly the normalized finite readout in (Y.13). -/
theorem original_sphere_scaled_readout_of_absolute
    (o : OrbitSurface Γ) (hArea : OrbitSurface.area Γ univ ≠ ⊤) (s : ℝ) (hs : 0 < s) :
    compactGHPRescale s hs ((OrbitSurface.area Γ univ).toReal⁻¹).toNNReal
      (toCompactGHP (originalSphereAbsoluteTrimPointedMeasured Γ o hArea)) =
      toCompactGHP (originalSphereScaledTrimPointedMeasured Γ o hArea s hs) := by
  let μ := OrbitSurface.area Γ
  let T := originalSphereUnitCuspProjection Γ
  let b := (μ univ).toReal⁻¹.toNNReal
  let X := originalSphereAbsoluteTrimPointedMeasured Γ o hArea
  let Y := originalSphereTrimPointedMeasured Γ o hArea
  let U := (scaleCompact X s hs b).toPointedMeasured
  let V := (originalSphereScaledTrimPointedMeasured Γ o hArea s hs).toPointedMeasured
  let K := originalSphereTrimCarrier Γ o
  let j : K → OrbitSurface Γ := Subtype.val
  have hK : IsClosed K :=
    (original_sphere_retained_isCompact Γ hArea).isClosed.union isClosed_singleton
  have hj : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hK.measurableSet
  have hT : Measurable T := hj.measurable.comp (original_sphere_trim_projection_measurable Γ o)
  have hB : (b : ℝ≥0∞) = (μ univ)⁻¹ := by
    have hInv : (μ univ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr
      (WP.Geometry.HyperbolicModel.CompleteFiniteType.actual_area_positive Γ).ne'
    change (((μ univ).toReal⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) = (μ univ)⁻¹
    rw [← ENNReal.ofReal_coe_nnreal,Real.coe_toNNReal _ (inv_nonneg.mpr ENNReal.toReal_nonneg),
      ← ENNReal.toReal_inv, ENNReal.ofReal_toReal hInv]
  let μX : Measure K := X.measure
  let μY : Measure K := Y.measure
  have hAbs : μX.map j = μ.map T := by
    change (Measure.comap j (μ.map T)).map j = μ.map T
    rw [map_comap_subtype_coe hK.measurableSet,Measure.restrict_map hT hK.measurableSet]
    rw [show T ⁻¹' K = univ from eq_univ_of_forall (fun x => Or.inl (mem_range_self x)),
      Measure.restrict_univ]
  have hNorm : (b : ℝ≥0∞) • μX = μY := by
    apply hj.map_injective
    have hp := (original_sphere_trim_measure_pushforward Γ o hArea).1
    change μY.map j = ((μ univ)⁻¹ • μ).map T at hp
    rw [Measure.map_smul _ hj.measurable.aemeasurable,hAbs,hp,
      Measure.map_smul _ hT.aemeasurable,hB]
  let idEq : U ≃ V := Equiv.refl K
  have hIso : Isometry idEq := Isometry.of_dist_eq (fun _ _ => rfl)
  apply Quot.sound
  refine ⟨⟨idEq,hIso⟩,rfl,?_⟩
  change Measure.map (id : K → K) ((b : ℝ≥0∞) • μX) = (1 : ℝ≥0∞) • μY
  rw [Measure.map_id,one_smul]
  exact hNorm

section MeasurableFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1

local instance finiteTrimLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance finiteTrimLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- The whole original compact trimmed readout is the pointwise eventual
value of its Borel projected windows of integer radii. No random
bound on the physical diameter is required. -/
theorem measurable_originalSphereAbsoluteTrimPointedMeasured {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (root : A → ℍ) (hRoot : Measurable root) [∀ a, Fintype (ParabolicCuspClass (l a).group)]
    (hArea : ∀ a, OrbitSurface.area (l a).group univ ≠ ⊤) :
    Measurable (fun a => toCompactGHP (originalSphereAbsoluteTrimPointedMeasured (l a).group
      (OrbitSurface.projection (l a).group (root a)) (hArea a))) := by
  obtain ⟨P,T,hC,hLocal,hT,hCan,hProjectedArea,hBorel⟩ :=
    measurable_actual_projectedUnitWindow G hG l root hRoot
  let F (n : ℕ) (a : A) :=
    toCompactGHP (compactProjectedUnitWindow (l a).group (T a) (hC a) (hLocal a)
      (OrbitSurface.projection (l a).group (root a)) (n : ℝ≥0))
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply measurable_of_tendsto_metrizable (f := F) (fun n => hBorel (n : ℝ≥0))
  rw [tendsto_pi_nhds]
  intro a
  let o := OrbitSurface.projection (l a).group (root a)
  have hCompact : IsCompact (originalSphereTrimCarrier (l a).group o) :=
    (original_sphere_retained_isCompact (l a).group (hArea a)).union isCompact_singleton
  obtain ⟨r,hr⟩ := hCompact.isBounded.subset_closedBall o
  obtain ⟨n,hn⟩ := exists_nat_ge r
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with k hk
  symm
  apply originalSphere_absolute_trim_eq_projected_window (l a).group o (hArea a) (T a) (hCan a)
    (hC a) (hLocal a) (k : ℝ≥0)
  exact hr.trans (closedBall_subset_closedBall (hn.trans (by exact_mod_cast hk)))

/-- The total original area of the effective quotient is a Borel
readout from increasing physical closed balls. -/
theorem measurable_lifted_total_sphere_area {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (root : A → ℍ) (hRoot : Measurable root) :
    Measurable (fun a => OrbitSurface.area (l a).group univ) := by
  have hB (n : ℕ) : Measurable (fun a => rootedClosedBallArea (G a) (root a) (n : ℝ)) :=
    measurable_rootedClosedBallArea hG hRoot measurable_const
  have hSum (a : A) : OrbitSurface.area (l a).group univ =
      ⨆ n : ℕ, rootedClosedBallArea (G a) (root a) (n : ℝ) := by
    let o := OrbitSurface.projection (l a).group (root a)
    let B (n : ℕ) := closedBall o (n : ℝ)
    have hm : Monotone B := fun _ _ h => closedBall_subset_closedBall (Nat.cast_le.mpr h)
    have hCover : (⋃ n, B n) = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨n,hn⟩ := exists_nat_ge (dist x o)
      exact mem_iUnion.mpr ⟨n,mem_closedBall.mpr hn⟩
    rw [← hCover, hm.measure_iUnion]
    simp_rw [B,o,lifted_rootedClosedBallArea_eq]
  exact (funext hSum).symm ▸ Measurable.iSup hB

private theorem continuous_rescale_fixed_distance (s : ℝ) (hs : 0 < s) :
    Continuous (fun p : ℝ≥0 × CompactGHP => compactGHPRescale s hs p.1 p.2) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply continuous_iff_continuousAt.mpr
  intro p
  exact compact_ghp_rescale_tendsto (𝓝 p) Prod.snd p.2 (fun _ => s) (fun _ => hs) Prod.fst
    s hs p.1 tendsto_const_nhds continuousAt_fst continuousAt_snd

/-- The original normalized scaled whole finite compact WP readout in
(Y.13) is Borel on the same actual finite group and original root. -/
theorem measurable_originalSphereScaledTrimPointedMeasured {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (root : A → ℍ) (hRoot : Measurable root) [∀ a, Fintype (ParabolicCuspClass (l a).group)]
    (hArea : ∀ a, OrbitSurface.area (l a).group univ ≠ ⊤) (s : ℝ) (hs : 0 < s) :
    Measurable (fun a => toCompactGHP (originalSphereScaledTrimPointedMeasured (l a).group
      (OrbitSurface.projection (l a).group (root a)) (hArea a) s hs)) := by
  let b (a : A) : ℝ≥0 := ((OrbitSurface.area (l a).group univ).toReal⁻¹).toNNReal
  have hAreaBorel := measurable_lifted_total_sphere_area G hG l root hRoot
  have hB : Measurable b := measurable_real_toNNReal.comp
    ((ENNReal.measurable_toReal.comp hAreaBorel).inv)
  let X (a : A) := toCompactGHP (originalSphereAbsoluteTrimPointedMeasured (l a).group
    (OrbitSurface.projection (l a).group (root a)) (hArea a))
  have hX : Measurable X := measurable_originalSphereAbsoluteTrimPointedMeasured G hG l root hRoot hArea
  let f (a : A) := compactGHPRescale s hs (b a) (X a)
  have hf : Measurable f := (continuous_rescale_fixed_distance s hs).measurable.comp (hB.prodMk hX)
  have he (a : A) := original_sphere_scaled_readout_of_absolute (l a).group
    (OrbitSurface.projection (l a).group (root a)) (hArea a) s hs
  exact (funext he) ▸ hf

open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding

/-- The finite comparison (Y.13) on the literal marked WP quotient,
with both compact readouts proved Borel. The labelled common metric
and the vanishing cost are the remaining source comparison. -/
theorem original_finite_sphere_ghp_law_of_measurable_quotient_coupling
    {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)]
    (P : ∀ n, Measure (Ωs n)) [∀ n, IsProbabilityMeasure (P n)]
    (G : ∀ n, Ωs n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (l : ∀ n w, SL2Lift (Deck (G n w)))
    (root : ∀ n, Ωs n → ℍ) (hRoot : ∀ n, Measurable (root n))
    [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hArea : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (code : ∀ n, Ωs n → LifetimeLabelPaths) (time : ∀ n, Ωs n → I)
    (hJoint : ∀ n, Measurable (fun w => (code n w,time n w)))
    (hSource : ∀ n, (P n).map (fun w => (code n w,time n w)) =
      S.toMeasure.prod (volume : Measure I)) :
    let o n w := OrbitSurface.projection (l n w).group (root n w)
    let s (n : ℕ) := ((n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0<s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    let X (n : ℕ) (w : Ωs n) :=
      originalSphereScaledTrimPointedMeasured (l n w).group (o n w) (hArea n w) (s n) (hs n)
    let R (w : LifetimeLabelPaths × I) := originalMeasuredSphereLimitAt cWP AnalyticClosure.actual_cWP_pos w.1 w.2
    let Y (n : ℕ) (w : Ωs n) := R (code n w,time n w)
    let hX (n : ℕ) : Measurable (fun w => toCompactGHP (X n w)) :=
      measurable_originalSphereScaledTrimPointedMeasured (G n) (hG n) (l n)
        (root n) (hRoot n) (hArea n) (s n) (hs n)
    ∀ m : (∀ n w, MetricSpace (X n w ⊕ Y n w)),
    (∀ n w, CompatibleSumMetric (X n w).toPointedMeasured (Y n w).toPointedMeasured (m n w)) →
    (∀ ε > 0, Tendsto (fun n => P n
      {w | ε < commonAmbientGHPCost (X n w).toPointedMeasured (Y n w).toPointedMeasured (m n w)})
        atTop (𝓝 0)) →
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    let U (n : ℕ) : ProbabilityMeasure CompactGHP :=
      ⟨(P n).map (fun w => toCompactGHP (X n w)),
        (Measure.isProbabilityMeasure_map_iff (hX n).aemeasurable).mpr inferInstance⟩
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) :=
      ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    Tendsto U atTop (𝓝 (V.map (fun w => toCompactGHP (R w)))) := by
  intro o s hs X R Y hX m hM hCost
  exact original_finite_sphere_ghp_law_of_source_coupling P (fun n w => (l n w).group)
    hArea o S code time hJoint hSource hX (measurable_originalMeasuredSphereLimitAt cWP actual_cWP_pos)
    m hM hCost

/-- For the same actual intermediate quotient and Brownian code law,
only the finite distance error in probability is needed to infer the
scaled intermediate probability-law convergence. -/
theorem original_intermediate_wp_ghp_law_of_measurable_quotient_coupling
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (S : ProbabilityMeasure (LifetimeLabelPaths × unitInterval))
    (code : ∀ n, Ω n → LifetimeLabelPaths × unitInterval) (hCode : ∀ n, Measurable (code n))
    (hSource : ∀ n, (P n).map (code n) = S.toMeasure)
    (R α : ℝ) (hR : 0 < R) (hα : 0 < α) (L : ℕ → ℝ) (hL : ∀ n, 0 < L n)
    (hScale : Tendsto L atTop atTop)
    (G : ∀ n, Ω n → SurfaceGroup) (hG : ∀ n, Measurable (G n))
    (l : ∀ n w, SL2Lift (Deck (G n w)))
    (root : ∀ n, Ω n → ℍ) (hRoot : ∀ n, Measurable (root n))
    [∀ n w, Fintype (ParabolicCuspClass (l n w).group)]
    (hFinite : ∀ n w, OrbitSurface.area (l n w).group univ ≠ ⊤)
    (hSphere : ∀ n w, geometricGenus (l n w).group (hFinite n w) = 0)
    (hCusps : ∀ n w, Fintype.card (ParabolicCuspClass (l n w).group) = intermediateSize R α (L n) + 1) :
    let o n w := OrbitSurface.projection (l n w).group (root n w)
    let m n := intermediateSize R α (L n)
    let d n := (m n : ℝ) ^ (1 / 4 : ℝ)
    let hd n : 0 < d n := Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (div_pos (mul_pos hR (hL n)) hα) 4))) _
    let X n w := toCompactGHP (originalSphereScaledTrimPointedMeasured
      (l n w).group (o n w) (hFinite n w) (d n)⁻¹ (inv_pos.mpr (hd n)))
    let C (p : LifetimeLabelPaths × unitInterval) := toCompactGHP
      (originalMeasuredSphereLimitAt cWP actual_cWP_pos p.1 p.2)
    let Y n w := toCompactGHP (scaledIntermediateTrimPointedMeasured
      (l n w).group (o n w) (hFinite n w) (L n) (hL n))
    let _ : MetricSpace CompactGHP := CompactProper.compactClassMetric
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < dist (X n w) (C (code n w))}) atTop (𝓝 0)) →
    ∃ hY : ∀ n, Measurable (Y n),
      let V (n : ℕ) : ProbabilityMeasure CompactGHP :=
        ⟨(P n).map (Y n), (Measure.isProbabilityMeasure_map_iff (hY n).aemeasurable).mpr inferInstance⟩
      Tendsto V atTop (𝓝 (S.map (fun p => toCompactGHP (scaleCompact
        (originalMeasuredSphereLimitAt 1 zero_lt_one p.1 p.2) (R / α * cWP)
        (mul_pos (div_pos hR hα) actual_cWP_pos) ((cWP * R / α) ^ 4).toNNReal)))) := by
  intro o m d hd X C Y _ hDist
  have hX (n : ℕ) : Measurable (X n) :=
    measurable_originalSphereScaledTrimPointedMeasured (G n) (hG n) (l n)
      (root n) (hRoot n) (hFinite n) (d n)⁻¹ (inv_pos.mpr (hd n))
  exact original_intermediate_wp_ghp_law_of_finite_coupling P S code hCode hSource R α hR hα L hL hScale
    (fun n w => (l n w).group) o hFinite hSphere hCusps hX hDist

end MeasurableFamily

end WP.V5.Brownian
