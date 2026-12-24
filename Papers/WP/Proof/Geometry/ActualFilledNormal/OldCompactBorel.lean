import Papers.WP.Proof.Geometry.ActualFilledNormal.UpstairsAreaBorel
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassPointed
import Papers.WP.Proof.Local.BallBorel.ParametricCompactImage

/-! The actual compact old windows embedded in the original filled carrier.
Only measurable filled distances are needed after constructing the physical
upstairs measure and the exact marked compact image. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel
open WP.V5.Stage1 WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.MeasuredGeometry WP.V5.Spectral.FilledWeightCocycle WP.V5.Geometry.ConformalNormal

local instance compactLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance compactLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

abbrev fixedOldBall (r : ℝ≥0) := closedBall UpperHalfPlane.I (r : ℝ)

def oldCompactProjection (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (z : ℍ) :
    FilledPoint l.group := oldPoint l.group (OrbitSurface.projection l.group z)

local instance compactFilledMetric (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    MetricSpace (FilledPoint l.group) := groupMetric l.group

local instance compactFilledMeasurable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    MeasurableSpace (FilledPoint l.group) := borel _

local instance compactFilledBorel (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    BorelSpace (FilledPoint l.group) := ⟨rfl⟩

private theorem continuous_oldCompactProjection (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    Continuous (oldCompactProjection Γ l) :=
  (oldPoint_isOpenEmbedding l.group).continuous.comp (OrbitSurface.continuous_projection l.group)

/-- The image of the original upstairs closed ball in its actual filled carrier. -/
def oldCompactCarrier (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0) :
    Set (FilledPoint l.group) := oldCompactProjection Γ l '' fixedOldBall r

theorem isCompact_oldCompactCarrier (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0) :
    IsCompact (oldCompactCarrier Γ l r) :=
  (isCompact_closedBall _ _).image (continuous_oldCompactProjection Γ l)

def oldCompactAreaUpstairs (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0) :
    Measure (fixedOldBall r) :=
  (groupUpstairsModifiedArea Γ l).comap Subtype.val

theorem measurable_oldCompactAreaUpstairs {A : Type*} [MeasurableSpace A] (r : ℝ≥0)
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a))) :
    Measurable (fun a => oldCompactAreaUpstairs (G a) (l a) r) := by
  have hC : MeasurableSet (fixedOldBall r) := isClosed_closedBall.measurableSet
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [oldCompactAreaUpstairs,comap_subtype_coe_apply hC]
  exact (Measure.measurable_coe ((MeasurableEmbedding.subtype_coe hC).measurableSet_image.mpr hs)).comp
    (measurable_groupUpstairsModifiedArea G hG l)

instance (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0) :
    IsFiniteMeasure (oldCompactAreaUpstairs Γ l r) := by
  constructor
  have hP := (continuous_oldCompactProjection Γ l).measurable
  have hK := isCompact_oldCompactCarrier Γ l r
  have hMass : (groupUpstairsModifiedArea Γ l).map (oldCompactProjection Γ l) =
      areaMeasure (groupActualWeight l.group) := map_groupUpstairsModifiedArea Γ l
  let : IsLocallyFiniteMeasure (areaMeasure (groupActualWeight l.group)) :=
    group_areaMeasure_locallyFinite l.group
  rw [oldCompactAreaUpstairs,comap_subtype_coe_apply isClosed_closedBall.measurableSet,
    image_univ,Subtype.range_coe]
  calc
    _ ≤ groupUpstairsModifiedArea Γ l (oldCompactProjection Γ l ⁻¹' oldCompactCarrier Γ l r) :=
      measure_mono (fun x hx => ⟨x,hx,rfl⟩)
    _ = areaMeasure (groupActualWeight l.group) (oldCompactCarrier Γ l r) := by
      rw [← Measure.map_apply hP hK.isClosed.measurableSet,hMass]
    _ < ⊤ := hK.measure_lt_top

private def oldCompactRoot (r : ℝ≥0) : fixedOldBall r :=
  ⟨UpperHalfPlane.I,mem_closedBall_self r.property⟩

private def oldCompactMap (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0)
    (z : fixedOldBall r) : oldCompactCarrier Γ l r :=
  ⟨oldCompactProjection Γ l z.val,⟨z.val,z.property,rfl⟩⟩

private theorem continuous_oldCompactMap (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0) :
    Continuous (oldCompactMap Γ l r) :=
  ((continuous_oldCompactProjection Γ l).comp continuous_subtype_val).subtype_mk _

/-- The actual compact old window with its induced filled metric, original
root, and the pushforward of its physical upstairs area. -/
def groupOldCompact (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0) :
    CompactPointedMeasured where
  Carrier := oldCompactCarrier Γ l r
  metric := inferInstance
  measurable := inferInstance
  borel := inferInstance
  root := oldCompactMap Γ l r (oldCompactRoot r)
  measure := (oldCompactAreaUpstairs Γ l r).map (oldCompactMap Γ l r)
  compact := isCompact_iff_compactSpace.mp (isCompact_oldCompactCarrier Γ l r)
  finite := inferInstance

private theorem oldCompact_preimage_inter_dirichlet (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (r : ℝ≥0) :
    oldCompactProjection Γ l ⁻¹' oldCompactCarrier Γ l r ∩ dirichletDomain Γ =
      fixedOldBall r ∩ dirichletDomain Γ := by
  ext z
  constructor
  · rintro ⟨⟨w,hw,he⟩,hD⟩
    refine ⟨?_,hD⟩
    have hProj : OrbitSurface.projection l.group z = OrbitSurface.projection l.group w :=
      (oldPoint_isOpenEmbedding l.group).injective he.symm
    obtain ⟨A,hA⟩ := (OrbitSurface.projection_eq_iff l.group z w).mp hProj
    have hDom := hD (l.equivalence A)
    have hAction : l.equivalence A • z = w :=
      (CoherentLift.lift_action (Deck Γ) l A z).trans hA
    rw [hAction] at hDom
    have hZ : dist UpperHalfPlane.I z ≤ dist UpperHalfPlane.I w :=
      hDom.elim LT.lt.le (fun h => h.1.le)
    have hW : dist w UpperHalfPlane.I ≤ (r : ℝ) := hw
    exact mem_closedBall.mpr (by rw [dist_comm]; exact hZ.trans (by rwa [dist_comm]))
  · rintro ⟨hz,hD⟩
    exact ⟨⟨z,hz,rfl⟩,hD⟩

/-- The compact old windows carry the restriction of the exact area of
the same filled surface, because old Dirichlet lifts minimize radius. -/
theorem map_groupOldCompact_area (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (r : ℝ≥0) :
    (groupOldCompact Γ l r).measure.map (Subtype.val : oldCompactCarrier Γ l r → FilledPoint l.group) =
      (areaMeasure (groupActualWeight l.group)).restrict (oldCompactCarrier Γ l r) := by
  have hP := (continuous_oldCompactProjection Γ l).measurable
  have hS := (isCompact_oldCompactCarrier Γ l r).isClosed.measurableSet
  change ((oldCompactAreaUpstairs Γ l r).map (oldCompactMap Γ l r)).map Subtype.val = _
  rw [Measure.map_map measurable_subtype_coe (continuous_oldCompactMap Γ l r).measurable]
  change (oldCompactAreaUpstairs Γ l r).map (oldCompactProjection Γ l ∘ Subtype.val) = _
  rw [← Measure.map_map hP measurable_subtype_coe,oldCompactAreaUpstairs,
    map_comap_subtype_coe isClosed_closedBall.measurableSet]
  rw [← map_groupUpstairsModifiedArea Γ l]
  change ((groupUpstairsModifiedArea Γ l).restrict (fixedOldBall r)).map (oldCompactProjection Γ l) =
    ((groupUpstairsModifiedArea Γ l).map (oldCompactProjection Γ l)).restrict (oldCompactCarrier Γ l r)
  ext s hs
  rw [Measure.map_apply hP hs,Measure.restrict_apply (hP hs),Measure.restrict_apply hs,
    Measure.map_apply hP (hs.inter hS),preimage_inter]
  unfold groupUpstairsModifiedArea
  rw [withDensity_apply _ ((hP hs).inter isClosed_closedBall.measurableSet),
    withDensity_apply _ ((hP hs).inter (hP hS)),
    Measure.restrict_restrict ((hP hs).inter isClosed_closedBall.measurableSet),
    Measure.restrict_restrict ((hP hs).inter (hP hS)),
    inter_assoc,inter_assoc,oldCompact_preimage_inter_dirichlet Γ l r]

/-- The compact old windows exhaust all original points and are dense in
the actual filled metric, even for an infinite-area source. -/
theorem dense_iUnion_oldCompactCarrier (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    Dense (⋃ n : ℕ, oldCompactCarrier Γ l n) := by
  refine (denseRange_oldPoint l.group).mono ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group x
  obtain ⟨n,hn⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
  exact mem_iUnion.mpr ⟨n,z,mem_closedBall.mpr (by exact_mod_cast hn.le),rfl⟩

/-- Joint Borel distance on actual old representatives suffices for the
whole compact exhaustion image, with the original area already derived. -/
theorem measurable_groupOldCompact {A : Type} [MeasurableSpace A] (r : ℝ≥0)
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a)))
    (hDist : ∀ z w : ℍ,
      Measurable (fun a => dist (oldCompactProjection (G a) (l a) z)
        (oldCompactProjection (G a) (l a) w))) :
    Measurable (fun a => toCompactGHP (groupOldCompact (G a) (l a) r)) := by
  refine measurable_compactImageGHP (oldCompactRoot r) (fun a => groupOldCompact (G a) (l a) r)
    (fun a => oldCompactMap (G a) (l a) r) (fun a => continuous_oldCompactMap (G a) (l a) r)
    ?_ (fun _ => rfl) (fun a => oldCompactAreaUpstairs (G a) (l a) r)
    (measurable_oldCompactAreaUpstairs r G hG l) (fun _ => inferInstance) (fun _ => rfl) ?_
  · intro a x
    obtain ⟨z,hz,h⟩ := x.property
    exact ⟨⟨z,hz⟩,Subtype.ext h⟩
  · exact fun z w => hDist z.val w.val

end WP.V5.Spectral.ActualFilledNormal
