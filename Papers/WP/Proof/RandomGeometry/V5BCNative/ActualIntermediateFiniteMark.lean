import Papers.WP.Proof.RandomGeometry.V5BCNative.WPQStarClassCoupling.ProjectedProperScalingTV

/-! The exact compact and proper intermediate laws on the same strict
finite WP marked code. Neither measure nor physical root is resampled. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common VertexRoot RootPrefixGluing RootPrefixGeometry WP.V5.Brownian.BC.Geometry
open FiniteUniformRootMark FiniteMarkedBorel FiniteWPAreaLaw InfiniteAreaClassLaw
open QInfiniteRealization GraftRealizationProposal RootSourceAttachment
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactProper WP.V5.MeasuredGeometry.CompactGlobal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.SurfaceRooting
open WP.V5.Spectral.ActualFilledNormal WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.V5.Brownian.AnalyticClosure
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface
open WP.Geometry.HyperbolicModel.OrbitSurface

local instance strictFiniteLiftDiscrete (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    DiscreteTopology (finiteMarkedLift F q).group :=
  CoherentLift.lift_discrete _ (finiteMarkedLift F q)

local instance strictFiniteLiftFree (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    IsCancelSMul (finiteMarkedLift F q).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (markedGroup F q).property.2
  exact CoherentLift.lift_free _ (finiteMarkedLift F q)

/-- Cofiniteness of the literal coherent holonomy lift of the strict finite
surface. Both area measures are linked by the actual lift quotient map. -/
theorem finiteMarkedLift_area_ne_top (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    area (finiteMarkedLift F q).group univ ≠ ⊤ := by
  let l := finiteMarkedLift F q
  let t := forgetMark q.val
  have hC := finite_realization_cofinite t (F.realize ⟨t,q.property⟩)
  have hA : WP.V5.Local.Representation.area (markedGroup F q) univ = area l.group univ := by
    have h := (liftForward_measurePreserving (markedGroup F q) l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    simpa only [preimage_univ] using h.symm
  exact hA ▸ hC.2

local instance strictFiniteLiftCuspFintype (F : ClassicalFiniteGeometrySource) (q : StrictMarkedCode) :
    Fintype (ParabolicCuspClass (finiteMarkedLift F q).group) := by
  let _ : Finite (ParabolicCuspClass (finiteMarkedLift F q).group) :=
    finite_parabolicCuspClass _ (finiteMarkedLift_area_ne_top F q)
  exact Fintype.ofFinite _

/-- The literal compact intermediate carrier with the full projected area
at the actual developed original root. -/
def finiteMarkedIntermediateClass (F : ClassicalFiniteGeometrySource)
    (L : ℝ) (hL : 0 < L) (q : StrictMarkedCode) : CompactGHP :=
  let l := finiteMarkedLift F q
  let o := projection l.group (developedPoint F q)
  toCompactGHP (scaledIntermediateTrimPointedMeasured l.group o
    (finiteMarkedLift_area_ne_top F q) L hL)

private theorem scaledIntermediate_compact_eq_absolute
    (F : ClassicalFiniteGeometrySource) (L : ℝ) (hL : 0 < L) (q : StrictMarkedCode) :
    let l := finiteMarkedLift F q
    let o := projection l.group (developedPoint F q)
    let hA := finiteMarkedLift_area_ne_top F q
    finiteMarkedIntermediateClass F L hL q =
      compactGHPRescale L⁻¹ (inv_pos.mpr hL) ((vWP*L^4)⁻¹).toNNReal
        (toCompactGHP (originalSphereAbsoluteTrimPointedMeasured l.group o hA)) := by
  intro l o hA
  let X := scaledIntermediateTrimPointedMeasured l.group o hA L hL
  let D := finiteProjectedReadout F
  let b := ((vWP*L^4)⁻¹).toNNReal
  let Y := scaleCompact (originalSphereAbsoluteTrimPointedMeasured l.group o hA) L⁻¹ (inv_pos.mpr hL) b
  have h := actual_scaled_intermediate_eq_scaled_properProjectedUnit l.group o hA L hL
    (D.projectionMap q) (D.canonical q) (D.closedCore q) (D.locallyFinite q)
  have hAux (T : SLOrbitSurface l.group → SLOrbitSurface l.group)
      (hCan : IsUnitCuspProjector l.group T) (hC : IsClosed (range T))
      (hMass : IsLocallyFiniteMeasure ((area l.group).map T)) :
      toProperGHP (scaleProper L⁻¹ (inv_pos.mpr hL) b
        (properProjectedUnit l.group T hC hMass o)) =
        toProperGHP Y.toProper := by
    have hE := actual_unit_cusp_projector_unique l.group T _ hCan
      (original_sphere_unit_projector_canonical l.group)
    subst T
    apply Quot.sound
    exact ⟨IsometryEquiv.refl _,rfl,Measure.map_id⟩
  have hXY : toProperGHP X.toProper = toProperGHP Y.toProper :=
    h.symm.trans (hAux _ (D.canonical q) (D.closedCore q) (D.locallyFinite q))
  exact Quot.sound ((ProperZero.proper_quotient_relation_bridges X.toProper Y.toProper).1.mp hXY)

theorem measurable_finiteMarkedIntermediateClass (F : ClassicalFiniteGeometrySource)
    (L : ℝ) (hL : 0 < L) : Measurable (finiteMarkedIntermediateClass F L hL) := by
  let _ : MetricSpace CompactGHP := compactClassMetric
  let X (q : StrictMarkedCode) := toCompactGHP (originalSphereAbsoluteTrimPointedMeasured
    (finiteMarkedLift F q).group (projection (finiteMarkedLift F q).group (developedPoint F q))
    (finiteMarkedLift_area_ne_top F q))
  have he : finiteMarkedIntermediateClass F L hL =
      compactGHPRescale L⁻¹ (inv_pos.mpr hL) ((vWP*L^4)⁻¹).toNNReal ∘ X :=
    funext (scaledIntermediate_compact_eq_absolute F L hL)
  rw [he]
  exact (compact_ghp_rescale_lipschitz L⁻¹ (inv_pos.mpr hL) _).continuous.measurable.comp
    (measurable_originalSphereAbsoluteTrimPointedMeasured (markedGroup F) (measurable_markedGroup F)
      (finiteMarkedLift F) (developedPoint F) (measurable_developedPoint F) (finiteMarkedLift_area_ne_top F))

/-- The entire compact intermediate probability law on the actual
conditionally area-rooted finite code. -/
def finiteIntermediateCompactLaw (F : ClassicalFiniteGeometrySource) (N : ℕ) (hN : 0 < N)
    (L : ℝ) (hL : 0 < L) : ProbabilityMeasure CompactGHP := by
  let _ : IsProbabilityMeasure (strictMarkedLaw N) := by
    apply (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mp
    rw [strictMarkedLaw_map_val N hN]
    exact markedCodeLaw_probability ⟨0,le_rfl,Real.pi_pos⟩ N hN
  exact ⟨(strictMarkedLaw N).map (finiteMarkedIntermediateClass F L hL),
    (Measure.isProbabilityMeasure_map_iff (measurable_finiteMarkedIntermediateClass F L hL).aemeasurable).mpr
      inferInstance⟩

/-- The canonical compact weak law and the actual proper projected law
refer to the same finite surface from the same WP sample. -/
theorem finiteIntermediateCompactLaw_map_proper (F : ClassicalFiniteGeometrySource)
    (N : ℕ) (hN : 0 < N) (L : ℝ) (hL : 0 < L) :
    ((finiteIntermediateCompactLaw F N hN L hL).map compactToProperClass).toMeasure =
      finiteScaledProjectedProperLaw F N L⁻¹ (inv_pos.mpr hL) ((vWP*L^4)⁻¹).toNNReal := by
  rw [ProbabilityMeasure.toMeasure_map]
  change ((strictMarkedLaw N).map (finiteMarkedIntermediateClass F L hL)).map compactToProperClass = _
  rw [Measure.map_map measurable_compactToProperClass (measurable_finiteMarkedIntermediateClass F L hL)]
  unfold finiteScaledProjectedProperLaw
  congr 1
  funext q
  let l := finiteMarkedLift F q
  let o := projection l.group (developedPoint F q)
  let D := finiteProjectedReadout F
  change toProperGHP (scaledIntermediateTrimPointedMeasured l.group o
    (finiteMarkedLift_area_ne_top F q) L hL).toProper = _
  exact (actual_scaled_intermediate_eq_scaled_properProjectedUnit l.group o
    (finiteMarkedLift_area_ne_top F q) L hL
    (D.projectionMap q) (D.canonical q) (D.closedCore q) (D.locallyFinite q)).symm

/-- The actual intermediate compact law is read on stable finite sizes.
Before the source size becomes stable, the initial terms use the
smallest stable sphere. That initial convention drops out eventually. -/
def actualIntermediateCompactLawAt (F : ClassicalFiniteGeometrySource)
    (R α L : ℝ) (hL : 0 < L) : ProbabilityMeasure CompactGHP :=
  finiteIntermediateCompactLaw F (max 1 (intermediateSize R α L - 1))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) L hL

/-- At all sufficiently large physical scales the actual compact law
has exactly the same proper law used by the growing-window coupling. -/
theorem actualIntermediateCompactLawAt_map_proper_eventually
    (F : ClassicalFiniteGeometrySource) (R α : ℝ) (hR : 0 < R) (hα : 0 < α)
    (L : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hLim : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop,
      ((actualIntermediateCompactLawAt F R α (L n) (hL n)).map compactToProperClass).toMeasure =
        finiteScaledProjectedProperLaw F (intermediateSize R α (L n) - 1)
          (L n)⁻¹ (inv_pos.mpr (hL n)) ((vWP*(L n)^4)⁻¹).toNNReal := by
  have ha : Tendsto (fun n => R * L n / α) atTop atTop := by
    have h := hLim.const_mul_atTop (div_pos hR hα)
    convert h using 1
    funext n
    ring
  have hm : Tendsto (fun n => intermediateSize R α (L n)) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_pow_atTop (by decide : (4 : ℕ) ≠ 0)).comp ha)
  filter_upwards [hm.eventually_ge_atTop 2] with n hn
  have he : max 1 (intermediateSize R α (L n) - 1) = intermediateSize R α (L n) - 1 :=
    max_eq_right (by omega)
  rw [actualIntermediateCompactLawAt, finiteIntermediateCompactLaw_map_proper,he]

end WP.V5.Brownian.BC.WPQStarClassCoupling
