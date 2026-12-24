import Papers.WP.Proof.Local.ParameterWindowLaw.Source
import Papers.WP.Proof.Geometry.ProperMeasuredZero.Restrictions
import Papers.WP.Proof.Local.Targets.MeasuredQuotientBaseProofs

noncomputable section
set_option autoImplicit false
universe v w z
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Metric Filter
open scoped UpperHalfPlane ENNReal Classical Topology NNReal
namespace WP.V5.Local.ParameterLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.InvariantLaw WP.V5.MeasuredGeometry

lemma plane_deck_eq_one (a : Deck planeGroup) : a=1 := by
  apply Subtype.ext
  have h : (a:PSL2)∈(⊥ : Subgroup PSL2):=a.property
  exact Subgroup.mem_bot.mp h

lemma plane_orbit_singleton (w : ℍ) : MulAction.orbit (Deck planeGroup) w={w} := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,ha⟩:=MulAction.mem_orbit_iff.mp hz
    rw [plane_deck_eq_one a,one_smul] at ha
    exact mem_singleton_iff.mpr ha.symm
  · intro hz
    have he:=mem_singleton_iff.mp hz
    subst z
    exact MulAction.mem_orbit_self w

theorem plane_projection_bijective : Function.Bijective (projection planeGroup) := by
  refine ⟨?_,projection_surjective planeGroup⟩
  intro z w h
  obtain ⟨a,ha⟩:=(projection_eq_iff planeGroup z w).mp h
  rw [plane_deck_eq_one a,one_smul] at ha
  exact ha

/-- Literal native hyperbolic metric, without a chosen substitute metric. -/
theorem plane_projection_isometry (C : QuotientClassicalGeometry) :
    let := metricSpaceFromSpecification planeGroup (C.geometry planeGroup)
    Isometry (projection planeGroup) := by
  let := metricSpaceFromSpecification planeGroup (C.geometry planeGroup)
  apply Isometry.of_dist_eq
  intro z w
  rw [installed_dist_eq planeGroup (C.geometry planeGroup),quotientDistance_projection,
    orbitDistance,plane_orbit_singleton,Metric.infDist_singleton]

theorem plane_dirichletDomain : dirichletDomain planeGroup=univ := by
  apply eq_univ_of_forall
  intro z
  change ∀a : Deck planeGroup,dist UpperHalfPlane.I z<dist UpperHalfPlane.I (a • z) ∨
    dist UpperHalfPlane.I z=dist UpperHalfPlane.I (a • z) ∧ coordinateLE z (a • z)
  intro a
  rw [plane_deck_eq_one a,one_smul]
  exact Or.inr ⟨rfl,Or.inr ⟨rfl,le_rfl⟩⟩

/-- Literal Poincare area, with no renormalization. -/
theorem plane_projection_measurePreserving :
    MeasurePreserving (projection planeGroup) (volume : Measure ℍ) (area planeGroup) := by
  refine ⟨measurable_projection planeGroup,?_⟩
  rw [area,plane_dirichletDomain,Measure.restrict_univ]

/-- The genuine hyperbolic-plane pointed measured object at the original I. -/
def actualH2Pointed : ProperPointedMeasured where
  Carrier:=ℍ
  metric:=inferInstance
  measurable:=inferInstance
  borel:=inferInstance
  root:=UpperHalfPlane.I
  measure:=volume
  proper:=inferInstance
  locallyFinite:=inferInstance

/-- The whole plane quotient, root and FULL measure match the actual H2 model. -/
theorem plane_pointed_measured_isometry (C : QuotientClassicalGeometry) :
    RootedMeasuredIsometry actualH2Pointed.toPointedMeasured (quotientPointed C planeGroup).toPointedMeasured := by
  let := metricSpaceFromSpecification planeGroup (C.geometry planeGroup)
  let e : ℍ≃ᵢOrbitSurface planeGroup:=
    ⟨Equiv.ofBijective (projection planeGroup) plane_projection_bijective,plane_projection_isometry C⟩
  exact ⟨e,rfl,plane_projection_measurePreserving.map_eq⟩

/-- Every original closed ambient ball, including radius zero, is identified. -/
theorem plane_quotient_ball_eq_actualH2 (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    quotientBall C planeGroup r=compactBallGHP actualH2Pointed r := by
  have hclass : toProperGHP actualH2Pointed=quotientClass C planeGroup:=
    Quot.sound (plane_pointed_measured_isometry C)
  have h:=congrArg (fun q : ProperGHP=>measuredBall q r) hclass
  change measuredBall (toProperGHP actualH2Pointed) r=
    measuredBall (toProperGHP (quotientPointed C planeGroup)) r at h
  rw [measuredBall_mk,measuredBall_mk] at h
  exact h.symm

/-- Explicit original plane-ball probability, with the actual full restricted area. -/
theorem plane_ballLaw_eq_dirac_actualH2 (C : QuotientClassicalGeometry) (r : ℝ≥0) :
    ballLaw C (unframedQuotientLaw C (Measure.dirac planeGroup)) r=
      Measure.dirac (compactBallGHP actualH2Pointed r) := by
  rw [unframedQuotientLaw_ballLaw,
    Measure.map_dirac' (measurable_quotientBall C r),plane_quotient_ball_eq_actualH2]

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- The original positive-density family tends to the literal H2/I/volume
ball law at lambda down to zero. This is a parameter endpoint, not an extra
prelimit zero-density assumption. -/
theorem original_annealed_family_plane_actualH2 (SB : SourceBundle A hc)
    (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
    (T : MulticurveTopology.{0,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (C : QuotientClassicalGeometry)
    (laws : PositiveDensity→Measure (HyperbolicClass C))
    (hlaws : ∀p,AnnealedAt SB C p.val (laws p)) (r : ℝ≥0) :
    Filter.Tendsto (fun p : PositiveDensity=>WP.V5.Local.Factorial.totalVariationDistance
      (ballLaw C (laws p) r) (Measure.dirac (compactBallGHP actualH2Pointed r)))
      planeParameterFilter (𝓝 0) := by
  simpa only [plane_ballLaw_eq_dirac_actualH2] using
    (original_annealed_family_continuous_plane SB W0 S T MI C laws hlaws).2 r

theorem positiveDensity_range : Set.range (fun p : PositiveDensity=>p.val)=Ioi (0:ℝ) := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact p.property
  · intro hx
    exact ⟨⟨x,hx⟩,rfl⟩

/-- The subtype presentation has exactly the original positive right-neighborhood filter. -/
theorem map_planeParameterFilter :
    Filter.map (fun p : PositiveDensity=>p.val) planeParameterFilter=𝓝[>] (0:ℝ) := by
  apply Filter.map_comap_of_mem
  rw [positiveDensity_range]
  exact (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))

instance planeParameterFilter_neBot : NeBot planeParameterFilter := by
  apply Filter.NeBot.comap_of_range_mem (inferInstance : NeBot (𝓝[>] (0:ℝ)))
  rw [positiveDensity_range]
  exact (self_mem_nhdsWithin : Ioi (0:ℝ)∈𝓝[>] (0:ℝ))

/-- The positive subtype also retains the full original infinity parameter filter. -/
theorem map_infinityParameterFilter :
    Filter.map (fun p : PositiveDensity=>p.val) infinityParameterFilter=(atTop : Filter ℝ) := by
  apply Filter.map_comap_of_mem
  rw [positiveDensity_range]
  exact (eventually_gt_atTop (0:ℝ))

instance infinityParameterFilter_neBot : NeBot infinityParameterFilter := by
  apply Filter.NeBot.comap_of_range_mem (inferInstance : NeBot (atTop : Filter ℝ))
  rw [positiveDensity_range]
  exact (eventually_gt_atTop (0:ℝ))

end WP.V5.Local.ParameterLaw
