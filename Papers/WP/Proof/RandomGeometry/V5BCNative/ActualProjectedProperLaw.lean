import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedSupportLaws
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneLocalLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereTrimmedBorel

/-! The full projected area of the original rooted WP surfaces, including
the infinite source, and its agreement with the actual compact windows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Metric Filter MeasureTheory WP.V5.MeasuredGeometry
open scoped Topology ENNReal NNReal UpperHalfPlane MatrixGroups

namespace WP.V5.MeasuredGeometry

/-- Rescaling an ambient measured ball uses the exact inverse physical radius
and the entire restricted measure. -/
theorem compactBallGHP_scaleProper (X : ProperPointedMeasured)
    (a : ℝ) (ha : 0 < a) (b r : ℝ≥0) :
    compactBallGHP (scaleProper a ha b X) r =
      compactGHPRescale a ha b (compactBallGHP X (r / a.toNNReal)) := by
  let Y := scaleProper a ha b X
  let r₀ : ℝ≥0 := r / a.toNNReal
  let U := Y.closedBall r
  let V := scaleCompact (X.closedBall r₀) a ha b
  let C := @closedBall Y Y.metric.toPseudoMetricSpace Y.root r
  let D := closedBall X.root (r₀ : ℝ)
  have he : C = D := by
    have h := scaleProper_closedBall a ha b X X.root (r : ℝ)
    exact h.trans (by simp [D,r₀,Real.coe_toNNReal _ ha.le])
  let f : U ≃ᵢ V := {
    toFun := fun q => ⟨q.val,by
      change q.val ∈ D
      rw [← he]
      exact q.property⟩
    invFun := fun q => ⟨q.val,by
      change q.val ∈ C
      rw [he]
      exact q.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    isometry_toFun := Isometry.of_dist_eq (fun _ _ => rfl)
  }
  let i : U → Y := Subtype.val
  let j : V → Y := Subtype.val
  have hI : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hD : @MeasurableSet Y Y.measurable D := he ▸ isClosed_closedBall.measurableSet
  have hJ : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hD
  have hm : U.measure.map f = V.measure := by
    apply hJ.map_injective
    rw [Measure.map_map hJ.measurable f.continuous.measurable]
    change (Y.measure.comap i).map i =
      (((b : ℝ≥0∞) • X.measure.comap j)).map j
    rw [map_comap_subtype_coe isClosed_closedBall.measurableSet,
      Measure.map_smul _ hJ.measurable.aemeasurable]
    change ((b : ℝ≥0∞) • X.measure).restrict C =
      (b : ℝ≥0∞) • (X.measure.comap (Subtype.val : D → X)).map (Subtype.val : D → X)
    have hJMap : (X.measure.comap (Subtype.val : D → X)).map (Subtype.val : D → X) =
        X.measure.restrict D := map_comap_subtype_coe isClosed_closedBall.measurableSet X.measure
    rw [hJMap,he,Measure.restrict_smul]
  exact Quot.sound ⟨f,rfl,hm⟩

end WP.V5.MeasuredGeometry

namespace WP.V5.Spectral.ActualFilledNormal

open WP.Geometry.HyperbolicModel WP.V5.Local.Statements

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The whole augmented core with the original ambient metric and the
absolute pushforward of the actual area, for finite or infinite area. -/
def properProjectedUnit (T : OrbitSurface Γ → OrbitSurface Γ)
    (hC : IsClosed (range T))
    (hMass : IsLocallyFiniteMeasure ((OrbitSurface.area Γ).map T))
    (o : OrbitSurface Γ) : ProperPointedMeasured where
  Carrier := ↥(range T ∪ {o})
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := ⟨o,Or.inr rfl⟩
  measure := ((OrbitSurface.area Γ).map T).comap Subtype.val
  proper := ProperSpace.of_isClosed (hC.union isClosed_singleton)
  locallyFinite := by
    let _ : ProperSpace ↥(range T ∪ {o}) := ProperSpace.of_isClosed (hC.union isClosed_singleton)
    let μ := (OrbitSurface.area Γ).map T
    let _ : IsLocallyFiniteMeasure μ := hMass
    let _ : IsFiniteMeasureOnCompacts (μ.comap
        (Subtype.val : ↥(range T ∪ {o}) → OrbitSurface Γ)) :=
      IsFiniteMeasureOnCompacts.comap' μ continuous_subtype_val
        (MeasurableEmbedding.subtype_coe (hC.union isClosed_singleton).measurableSet)
    infer_instance

/-- The full proper core and the original projected-window construction
have exactly the same compact measured ball. -/
theorem compactBallGHP_properProjectedUnit (T : OrbitSurface Γ → OrbitSurface Γ)
    (hC : IsClosed (range T))
    (hMass : IsLocallyFiniteMeasure ((OrbitSurface.area Γ).map T))
    (o : OrbitSurface Γ) (R : ℝ≥0) :
    compactBallGHP (properProjectedUnit Γ T hC hMass o) R =
      toCompactGHP (compactProjectedUnitWindow Γ T hC hMass o R) := by
  let X := properProjectedUnit Γ T hC hMass o
  let K := range T ∪ {o}
  let L := closedBall o (R : ℝ) ∩ K
  let U := X.closedBall R
  let V := compactProjectedUnitWindow Γ T hC hMass o R
  let f : U ≃ᵢ V := {
    toFun := fun q => ⟨q.val.val,q.property,q.val.property⟩
    invFun := fun q => ⟨⟨q.val,q.property.2⟩,q.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    isometry_toFun := Isometry.of_dist_eq (fun _ _ => rfl)
  }
  let i : U → X := Subtype.val
  let j : X → OrbitSurface Γ := Subtype.val
  let k : V → OrbitSurface Γ := Subtype.val
  let μ := (OrbitSurface.area Γ).map T
  have hK : IsClosed K := hC.union isClosed_singleton
  have hL : IsClosed L := isClosed_closedBall.inter hK
  have hJ : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe hK.measurableSet
  have hI : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet
  have hQ : MeasurableEmbedding k := MeasurableEmbedding.subtype_coe hL.measurableSet
  have hM : U.measure.map f = V.measure := by
    apply hQ.map_injective
    rw [Measure.map_map hQ.measurable f.continuous.measurable]
    change ((μ.comap j).comap i).map (j ∘ i) = (μ.comap k).map k
    rw [← Measure.map_map hJ.measurable hI.measurable,
      map_comap_subtype_coe isClosed_closedBall.measurableSet,
      map_comap_subtype_coe hL.measurableSet,
      hJ.restrict_comap,hJ.map_comap]
    have hRange : range j = K := Subtype.range_coe
    rw [hRange,Measure.restrict_restrict hK.measurableSet]
    congr 1
    ext q
    constructor
    · rintro ⟨_,⟨⟨x,hx⟩,hy,rfl⟩⟩
      exact ⟨hy,hx⟩
    · rintro ⟨hR,hmem⟩
      exact ⟨hmem,⟨⟨q,hmem⟩,hR,rfl⟩⟩
  exact Quot.sound ⟨f,rfl,hM⟩

end WP.V5.Spectral.ActualFilledNormal

namespace WP.V5.Brownian

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Spectral.ActualFilledNormal
open AnalyticClosure

/-- The physical projected whole space on the actual finite group has the
same mass and distances as the intermediate sphere used in (Y.13). -/
theorem actual_scaled_intermediate_eq_scaled_properProjectedUnit
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [Fintype (ParabolicCuspClass Γ)] (o : OrbitSurface Γ)
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) (L : ℝ) (hL : 0 < L)
    (T : OrbitSurface Γ → OrbitSurface Γ) (hCan : IsUnitCuspProjector Γ T)
    (hC : IsClosed (range T))
    (hMass : IsLocallyFiniteMeasure ((OrbitSurface.area Γ).map T)) :
    toProperGHP (scaleProper L⁻¹ (inv_pos.mpr hL) ((vWP * L ^ 4)⁻¹).toNNReal
      (properProjectedUnit Γ T hC hMass o)) =
      toProperGHP (scaledIntermediateTrimPointedMeasured Γ o hArea L hL).toProper := by
  have h := actual_unit_cusp_projector_unique Γ T _ hCan (original_sphere_unit_projector_canonical Γ)
  subst T
  let T := originalSphereUnitCuspProjection Γ
  let K := originalSphereTrimCarrier Γ o
  let b := ((vWP * L ^ 4)⁻¹).toNNReal
  let X := scaleProper L⁻¹ (inv_pos.mpr hL) b (properProjectedUnit Γ T hC hMass o)
  let Y := scaledIntermediateTrimPointedMeasured Γ o hArea L hL
  let μ := OrbitSurface.area Γ
  let j : K → OrbitSurface Γ := Subtype.val
  have hJ : MeasurableEmbedding j := MeasurableEmbedding.subtype_coe
    (hC.union isClosed_singleton).measurableSet
  let f : X ≃ᵢ Y := ⟨Equiv.refl K,Isometry.of_dist_eq (fun _ _ => rfl)⟩
  have hT : Measurable T := hJ.measurable.comp (original_sphere_trim_projection_measurable Γ o)
  have hAbs : ((μ.map T).comap j).map j = μ.map T := by
    have hRange : range j = K := Subtype.range_coe
    have hK : MeasurableSet K := (hC.union isClosed_singleton).measurableSet
    rw [hJ.map_comap,hRange,Measure.restrict_map hT hK]
    rw [show T ⁻¹' K = univ from eq_univ_of_forall (fun x => Or.inl (mem_range_self x)),
      Measure.restrict_univ]
  apply Quot.sound
  refine ⟨f,rfl,?_⟩
  change (((b : ℝ≥0∞) • (μ.map T).comap j).map (id : K → K)) =
    ((b : ℝ≥0∞) • μ).map (originalSphereTrimProjection Γ o)
  rw [Measure.map_id]
  apply hJ.map_injective
  rw [Measure.map_smul _ hJ.measurable.aemeasurable,hAbs,
    Measure.map_map hJ.measurable (original_sphere_trim_projection_measurable Γ o)]
  change (b : ℝ≥0∞) • μ.map T = ((b : ℝ≥0∞) • μ).map T
  rw [Measure.map_smul _ hT.aemeasurable]

end WP.V5.Brownian

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteUniformRootMark FiniteMarkedBorel InfiniteAreaClassLaw InfiniteGraftBorel
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.ActualFilledNormal WP.V5.Stage1
open WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.Brownian.TangentCoding WP.V5.MeasuredGeometry.CompactProper
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Probability.SpineClassicalProposal

local instance projectedProperLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance projectedProperLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- The original whole proper carrier behind the Borel fixed-radius readouts. -/
def ActualProjectedReadout.properSpace {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → SurfaceGroup} {l : ∀ w, SL2Lift (Deck (G w))} {root : Ω → ℍ}
    (D : ActualProjectedReadout G l root) (w : Ω) : ProperPointedMeasured :=
  properProjectedUnit (l w).group (D.projectionMap w) (D.closedCore w) (D.locallyFinite w)
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l w).group (root w))

theorem ActualProjectedReadout.window_eq_ball {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → SurfaceGroup} {l : ∀ w, SL2Lift (Deck (G w))} {root : Ω → ℍ}
    (D : ActualProjectedReadout G l root) (r : ℝ≥0) (w : Ω) :
    compactBallGHP (D.properSpace w) r = D.window r w :=
  compactBallGHP_properProjectedUnit _ _ _ _ _ _

/-- The rescaled actual projected carrier has a Borel whole-class readout.
The mass parameter affects the pushed original area and keeps the same root. -/
theorem ActualProjectedReadout.measurable_scaled_properClass {Ω : Type*} [MeasurableSpace Ω]
    {G : Ω → SurfaceGroup} {l : ∀ w, SL2Lift (Deck (G w))} {root : Ω → ℍ}
    (D : ActualProjectedReadout G l root) (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    Measurable (fun w => toProperGHP (scaleProper a ha b (D.properSpace w))) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  apply measurable_proper_of_ball_classes
  intro n
  have he (w : Ω) :
      compactBallGHP (scaleProper a ha b (D.properSpace w)) (n : ℝ≥0) =
        compactGHPRescale a ha b (D.window ((n : ℝ≥0) / a.toNNReal) w) := by
    rw [compactBallGHP_scaleProper,D.window_eq_ball]
  simp_rw [he]
  exact (compact_ghp_rescale_lipschitz a ha b).continuous.measurable.comp
    (D.measurable_window _)

/-- The actual projected class is read directly from the supported native
infinite source, with its raw hyperbolic root and all pushed area. -/
def nativeScaledProjectedProperLaw (A : SupportedRealizations) (S : ClassicalSpineSource halfType)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : Measure ProperGHP :=
  (supportedSeedLaw S).map (fun w => toProperGHP
    (scaleProper a ha b ((nativeProjectedReadout A).properSpace w)))

/-- The same projected law with its coherent-lift certificate supplied
by the proof that constructs the native limit. -/
def nativeScaledProjectedProperLawOfExistence (A : SupportedRealizations)
    (h : NativeSeedLiftExists A) (S : ClassicalSpineSource halfType)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) : Measure ProperGHP :=
  (supportedSeedLaw S).map (fun w => toProperGHP
    (scaleProper a ha b ((nativeProjectedReadoutOfExistence A h).properSpace w)))

/-- The explicit proof selects the very same coherent lift and class law. -/
theorem nativeScaledProjectedProperLawOfExistence_eq (A : SupportedRealizations)
    (h : NativeSeedLiftExists A) (S : ClassicalSpineSource halfType)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    nativeScaledProjectedProperLawOfExistence A h S a ha b =
      nativeScaledProjectedProperLaw A S a ha b := rfl

theorem nativeScaledProjectedProperLaw_probability (A : SupportedRealizations)
    (S : ClassicalSpineSource halfType)
    (he : ∀ᵐ w ∂S.probability, ∀ M : ℝ, ∃ k : ℕ, trajectoryLabel w.val k < M)
    (a : ℝ) (ha : 0 < a) (b : ℝ≥0) :
    IsProbabilityMeasure (nativeScaledProjectedProperLaw A S a ha b) := by
  let _ : IsProbabilityMeasure (supportedSeedLaw S) := supportedSeedLaw_probability S he
  exact (Measure.isProbabilityMeasure_map_iff
    ((nativeProjectedReadout A).measurable_scaled_properClass a ha b).aemeasurable).mpr inferInstance

end WP.V5.Brownian.BC.WPQStarClassCoupling
