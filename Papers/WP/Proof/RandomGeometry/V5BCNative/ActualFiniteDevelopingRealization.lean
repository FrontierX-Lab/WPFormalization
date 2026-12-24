import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootGraftMetric
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Assembly

/-! Each original strict finite code is realized by its own developed
triangles and exact algebraic leaf-fold subgroup. -/

noncomputable section
open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot RootForestGeometry GraftDeterministic GraftRealizationProposal
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private def finiteRootTransportAtlas (t : FiniteTree)
    (D : GraftDevelopingAtlas (finiteRootGraft t)) :
    DevelopingAtlas (.inl t) where
  chart v := D.chart (finiteRootGraftVertexEquiv t v)
  root_chart := by rw [finiteRootGraftVertexEquiv_root,D.root_chart]
  edge_match v w j k r hp := by
    have h := D.edge_match _ _ j k r ((finite_root_graft_paired t v w j k).mp (Or.inl hp))
    rwa [finite_root_graft_centre,finite_root_graft_centre] at h

private theorem finiteRootTransport_holonomy (t : FiniteTree)
    (D : GraftDevelopingAtlas (finiteRootGraft t)) :
    holonomyGroup (finiteRootTransportAtlas t D) = graftHolonomyGroup D := by
  unfold holonomyGroup graftHolonomyGroup
  congr 1
  ext a
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨finiteRootGraftVertexEquiv t v,(finite_root_graft_leaf t v).mpr hv,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨v,rfl⟩ := (finiteRootGraftVertexEquiv t).surjective v
    exact ⟨v,(finite_root_graft_leaf t v).mp hv,rfl⟩

private theorem finiteRootTransport_holonomyRegularity (t : FiniteTree)
    (D : GraftDevelopingAtlas (finiteRootGraft t)) (H : GraftHolonomyRegularity D) :
    HolonomyRegularity (finiteRootTransportAtlas t D) := by
  have he := finiteRootTransport_holonomy t D
  exact ⟨he.symm ▸ H.closed,he.symm ▸ H.discrete,he.symm ▸ H.torsionFree⟩

private theorem finiteRootTransport_group (t : FiniteTree)
    (D : GraftDevelopingAtlas (finiteRootGraft t)) (H : GraftHolonomyRegularity D) :
    actualGroup (finiteRootTransportAtlas t D) (finiteRootTransport_holonomyRegularity t D H) =
      actualGraftGroup D H := by
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  exact Set.ext (fun a => show a ∈ holonomyGroup _ ↔ a ∈ graftHolonomyGroup D from by
    rw [finiteRootTransport_holonomy])

private theorem finiteRootGraft_proper (t : FiniteTree)
    (R : GraftRegularGluing (finiteRootGraft t)) :
    ProperSpace (GluedSurface (.inl t) (finiteRootChainMetric t)) := by
  let e := finiteRootGraftIsometry t
  let : ProperSpace (GraftedSurface (finiteRootGraft t) (finiteRootGraftMetric t)) := R.proper
  constructor
  intro x r
  have h := (isCompact_closedBall (e x) r).image e.symm.isometry.continuous
  have he : e.symm '' closedBall (e x) r = closedBall x r := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change dist (e.symm z) x ≤ r
      rw [←e.symm_apply_apply x,e.symm.isometry.dist_eq]
      exact hz
    · intro hy
      exact ⟨e y, by simpa only [mem_closedBall,e.isometry.dist_eq] using hy,e.symm_apply_apply y⟩
  exact he ▸ h

private theorem finiteRootTransport_regular (t : FiniteTree)
    (R : GraftRegularGluing (finiteRootGraft t)) : RegularGluing (.inl t) := by
  let e := finiteRootGraftIsometry t
  have hp (v : Vertex (.inl t)) :
      Continuous (pieceMap (.inl t) (finiteRootChainMetric t) v) := by
    have he : (e.symm : _ → _) ∘
        graftPiece (finiteRootGraft t) (finiteRootGraftMetric t) (finiteRootGraftVertexEquiv t v) =
        pieceMap (.inl t) (finiteRootChainMetric t) v := by
      funext z
      change e.symm (graftPiece _ _ _ z) = _
      rw [←finiteRootGraftIsometry_piece,e.symm_apply_apply]
    exact he ▸ e.symm.isometry.continuous.comp (R.pieces_continuous _)
  have hfinite : IsFiniteMeasure (gluedArea (.inl t) (finiteRootChainMetric t)) := by
    constructor
    rw [gluedArea,Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.map_apply (hp _).measurable MeasurableSet.univ,preimage_univ,
      triangleArea_mass,
      tsum_fintype,Finset.sum_const,nsmul_eq_mul]
    finiteness
  exact ⟨finiteRootChainMetric t,hp,finiteRootGraft_proper t R,inferInstance⟩

private theorem finiteRootRealization_of_group (t : FiniteTree) (R : RegularGluing (.inl t))
    (D : DevelopingAtlas (.inl t)) (H : HolonomyRegularity D)
    (Γ : SurfaceGroup) (hΓ : actualGroup D H = Γ) (Q : QuotientGeometrySpecification Γ)
    (e : letI := metricSpaceFromSpecification Γ Q
      GluedSurface (.inl t) R.metric ≃ᵢ OrbitSurface Γ)
    (hp : ∀ v z, e (pieceMap (.inl t) R.metric v z) = projection Γ (D.chart v • z.val))
    (hμ : MeasurePreserving e (gluedArea (.inl t) R.metric) (WP.V5.Local.Representation.area Γ)) :
    Nonempty (DevelopingRealization (.inl t)) := by
  subst Γ
  exact ⟨⟨R,D,H,Q,e,hp,hμ⟩⟩

/-- The exact complete developed finite surface before choosing its labelled
cusps. All coordinates and the unnormalized physical triangle area are fixed. -/
theorem exists_actual_finite_developing_realization (t : StrictFiniteTree 0) :
    Nonempty (DevelopingRealization (.inl t.val)) := by
  let g := finiteRootGraft t.val
  let : Finite (GraftVertex g) := Finite.of_equiv _ (finiteRootGraftVertexEquiv t.val)
  obtain ⟨R⟩ := graftFinite_developingRealization g (finiteRootGraftMetric t.val)
    (finite_root_graft_valid_patch t.val) (finite_root_graft_valid_children t)
  let Γ := actualGraftGroup R.atlas R.holonomy
  let := metricSpaceFromSpecification Γ R.orbitGeometry
  let e := finiteRootGraftIsometry t.val
  refine finiteRootRealization_of_group t.val (finiteRootTransport_regular t.val R.regular)
    (finiteRootTransportAtlas t.val R.atlas)
    (finiteRootTransport_holonomyRegularity t.val R.atlas R.holonomy)
    Γ (finiteRootTransport_group t.val R.atlas R.holonomy) R.orbitGeometry
    (e.trans R.isometry) ?_ ?_
  · intro v z
    change R.isometry (e (pieceMap (.inl t.val) (finiteRootChainMetric t.val) v z)) = _
    rw [finiteRootGraftIsometry_piece,R.onPieces]
    rfl
  · exact R.area_preserving.comp
      (finiteRootGraftIsometry_measurePreserving t.val R.regular.pieces_continuous)

end WP.V5.Brownian.BC.FiniteForestGeometry
