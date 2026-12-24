import Papers.WP.Proof.Geometry.ActualFilledNormal.OldCompactBorel
import Papers.WP.Proof.Geometry.ActualFilledNormal.UpstairsPolygonBorel
import Papers.WP.Proof.Geometry.ActualFilledNormal.NativeFilledClassEquality
import Papers.WP.Proof.Geometry.CompactGHPMetric.ProperExhaustion
import Papers.WP.Proof.Local.AreaRootedClasses.ReRooting

/-! Actual whole filled GHP measurability reduces to the original filled
distances between old representatives. The exhaustion retains the original
filled points, area and root on the same carrier throughout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.TupleIntegral
open WP.V5.Local.AreaRootedClasses WP.V5.Local.SurfaceRooting
open WP.V5.Stage1 WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactGlobal WP.V5.MeasuredGeometry.CompactProper

local instance wholeLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance wholeLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

local instance wholeFilledMetric (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    MetricSpace (FilledPoint l.group) := groupMetric l.group

local instance wholeFilledMeasurable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    MeasurableSpace (FilledPoint l.group) := borel _

local instance wholeFilledBorel (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    BorelSpace (FilledPoint l.group) := ⟨rfl⟩

abbrev groupFilledAt (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z : ℍ) : ProperPointedMeasured :=
  groupPointed l.group (oldCompactProjection Γ l z)

/-- The actual compact old windows converge in proper GHP to the single
complete filled source, including its area and original marked root. -/
theorem tendsto_groupOldCompact_class (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    Tendsto (fun n : ℕ => toProperGHP (groupOldCompact Γ l n).toProper)
      atTop (𝓝 (toProperGHP (groupFilledAt Γ l UpperHalfPlane.I))) := by
  let P := groupFilledAt Γ l UpperHalfPlane.I
  let K (n : ℕ) : Set P := oldCompactCarrier Γ l n
  have hK (n : ℕ) : IsCompact (K n) := isCompact_oldCompactCarrier Γ l n
  have hMono : Monotone K := by
    intro m n hmn
    exact Set.image_mono (closedBall_subset_closedBall (by exact_mod_cast hmn))
  have hRoot (n : ℕ) : P.root ∈ K n :=
    ⟨UpperHalfPlane.I,mem_closedBall_self (by positivity),rfl⟩
  have hFull : P.measure (⋃ n, K n)ᶜ = 0 := by
    have hMap : P.measure = (groupUpstairsModifiedArea Γ l).map (oldCompactProjection Γ l) :=
      (map_groupUpstairsModifiedArea Γ l).symm
    rw [hMap]
    change ((groupUpstairsModifiedArea Γ l).map (oldCompactProjection Γ l))
      (⋃ n : ℕ, oldCompactCarrier Γ l n)ᶜ = 0
    rw [Measure.map_apply]
    · have hEmpty : oldCompactProjection Γ l ⁻¹' (⋃ n, K n)ᶜ = ∅ := by
        ext z
        simp only [mem_preimage,mem_compl_iff,mem_iUnion,mem_empty_iff_false,iff_false,not_not]
        obtain ⟨n,hn⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
        exact ⟨n,z,mem_closedBall.mpr (by exact_mod_cast hn.le),rfl⟩
      rw [hEmpty,measure_empty]
    · change Measurable (oldPoint l.group ∘ OrbitSurface.projection l.group)
      exact ((oldPoint_isOpenEmbedding l.group).continuous.comp
        (OrbitSurface.continuous_projection l.group)).measurable
    · exact (MeasurableSet.iUnion (fun n => (hK n).isClosed.measurableSet)).compl
  have h := tendsto_properMeasuredCompactSubspace P K hK hMono hRoot
    (dense_iUnion_oldCompactCarrier Γ l) hFull
  convert h using 1
  funext n
  let X := groupOldCompact Γ l n
  let Y := properMeasuredCompactSubspace P (K n) (hK n) (hRoot n)
  refine Quot.sound ⟨IsometryEquiv.refl (K n),rfl,?_⟩
  change X.measure.map id = Y.measure
  rw [Measure.map_id]
  apply (MeasurableEmbedding.subtype_coe (hK n).isClosed.measurableSet).map_injective
  exact (map_groupOldCompact_area Γ l n).trans
    (map_comap_subtype_coe (hK n).isClosed.measurableSet P.measure).symm

/-- The measurable distance data on the fixed old cover give Borel proper
GHP for the whole actual filled family at its normalized old root. -/
theorem measurable_groupFilledAt_I_of_oldDistances {A : Type} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (hDist : ∀ z w : ℍ, Measurable (fun a =>
      dist (oldCompactProjection (G a) (l a) z) (oldCompactProjection (G a) (l a) w))) :
    Measurable (fun a => toProperGHP (groupFilledAt (G a) (l a) UpperHalfPlane.I)) := by
  let F (n : ℕ) (a : A) := toProperGHP (groupOldCompact (G a) (l a) n).toProper
  have hF (n : ℕ) : Measurable (F n) :=
    measurable_compactToProperClass.comp (measurable_groupOldCompact n G hG l hDist)
  let : MetricSpace ProperGHP := properClassMetric
  apply measurable_of_tendsto_metrizable (f := F) hF
  rw [tendsto_pi_nhds]
  exact fun a => tendsto_groupOldCompact_class (G a) (l a)

/-- The sole remaining metric identification needed by the fixed-root
actual filled class is the reverse dense polygon bound on old points. -/
theorem measurable_groupFilledAt_I_of_polygon_reverse (anchors : ℕ → ℍ)
    (hReverse : ∀ (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z w : ℍ),
      groupCountablePolygonCost Γ l anchors z w ≤ intrinsicEDist (groupActualWeight l.group)
        (oldCompactProjection Γ l z) (oldCompactProjection Γ l w)) :
    Measurable (fun Γ : SurfaceGroup => toProperGHP
      (groupFilledAt Γ (CoherentLift.classicalLift (Deck Γ) Γ.property.2) UpperHalfPlane.I)) := by
  let l (Γ : SurfaceGroup) := CoherentLift.classicalLift (Deck Γ) Γ.property.2
  apply measurable_groupFilledAt_I_of_oldDistances id measurable_id l
  intro z w
  have h := (measurable_groupCountablePolygonCost id measurable_id l anchors
    (fun _ => z) (fun _ => w) measurable_const measurable_const).ennreal_toReal
  convert h using 1
  funext Γ
  have hEq := le_antisymm (hReverse Γ (l Γ) z w)
    (group_intrinsicEDist_le_countablePolygonCost Γ (l Γ) anchors z w)
  simp only [id_eq]
  rw [hEq,← groupMetric_edist,edist_dist,ENNReal.toReal_ofReal dist_nonneg]

/-- The original filled source uses the same class when reading the chosen
old root in normalized coordinates. -/
theorem groupFilledAt_eq_normalized (C : QuotientClassicalGeometry) (Γ : SurfaceGroup)
    (l : SL2Lift (Deck Γ)) (o : ℍ) :
    let Δ := reframedSurface Γ (modelFrame (o,0))
    let m := CoherentLift.classicalLift (Deck Δ) Δ.property.2
    toProperGHP (groupFilledAt Γ l o) = toProperGHP (groupFilledAt Δ m UpperHalfPlane.I) := by
  intro Δ m
  exact group_filled_class_eq_of_native_old_class_eq C Γ Δ l m o UpperHalfPlane.I
    (quotientClass_modelFrame_eq_rootAt C Γ (o,0)).symm

/-- Universal fixed-root Borel measurability transports to every original
effective group and choice of measurable old mark. -/
theorem measurable_groupFilledAt_of_normalized {A : Type} [MeasurableSpace A]
    (C : QuotientClassicalGeometry)
    (hNorm : Measurable (fun Γ : SurfaceGroup => toProperGHP
      (groupFilledAt Γ (CoherentLift.classicalLift (Deck Γ) Γ.property.2) UpperHalfPlane.I)))
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (o : A → ℍ) (ho : Measurable o) :
    Measurable (fun a => toProperGHP (groupFilledAt (G a) (l a) (o a))) := by
  have h := hNorm.comp (measurable_reframedSurface.comp
    (hG.prodMk (continuous_modelFrame.measurable.comp (ho.prodMk (measurable_const (a := (0 : ℝ)))))))
  convert h using 1
  funext a
  exact groupFilledAt_eq_normalized C (G a) (l a) (o a)

end WP.V5.Spectral.ActualFilledNormal
