import Papers.WP.Proof.Geometry.CoherentSL.Primitive
import Papers.WP.Proof.Geometry.ActualConvexDomainCanonicalArea
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy

/-! The same actual convex source isometric to its literal image in the
full quotient of its actual lifted deck. No finiteness of the whole
quotient is required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.BorderedClassics
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Critical.ShortConfiguration

variable (S : QuotientSurface.{u}) (l : SL2Lift (sourceDeck S))

local instance sourceOrbitDeckDiscrete : DiscreteTopology l.group := source_lift_discrete S l

theorem source_invariant : Invariant l.group S.domain := by
  intro g z hz
  change (g : SL(2, ℝ)) • z ∈ S.domain
  rw [← sourceDeckLiftEquiv_action S l]
  exact S.invariant (sourceDeckLiftEquiv S l g) z hz

theorem source_projection_eq_iff {z w : ℍ} (hz : z ∈ S.domain) (hw : w ∈ S.domain) :
    S.project z = S.project w ↔
      OrbitSurface.projection l.group z = OrbitSurface.projection l.group w := by
  rw [S.fibers z hz w hw, OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨e, he⟩
    let g := (sourceDeckLiftEquiv S l).symm e
    refine ⟨g, ?_⟩
    change (g : SL(2, ℝ)) • z = w
    rw [← sourceDeckLiftEquiv_action S l, MulEquiv.apply_symm_apply]
    exact he
  · rintro ⟨g, hg⟩
    exact ⟨sourceDeckLiftEquiv S l g, (sourceDeckLiftEquiv_action S l g z).trans hg⟩

private theorem source_dist_projection {z w : ℍ} (hz : z ∈ S.domain) (hw : w ∈ S.domain) :
    dist (S.project z) (S.project w) =
      dist (OrbitSurface.projection l.group z) (OrbitSurface.projection l.group w) := by
  rw [S.quotient_distance z hz w hw, OrbitSurface.dist_projection]
  have hr : (fun q : ℍ => dist z q) '' MulAction.orbit l.group w =
      range (fun δ : S.Γ => dist z (δ.val w)) := by
    ext r
    constructor
    · rintro ⟨q, ⟨a, ha⟩, rfl⟩
      refine ⟨sourceDeckLiftEquiv S l a, ?_⟩
      change dist z ((sourceDeckLiftEquiv S l a).val w) = dist z q
      rw [sourceDeckLiftEquiv_action]
      exact congrArg (dist z) ha
    · rintro ⟨δ, rfl⟩
      refine ⟨δ.val w, ?_, rfl⟩
      apply MulAction.mem_orbit_iff.mpr
      refine ⟨(sourceDeckLiftEquiv S l).symm δ, ?_⟩
      change (((sourceDeckLiftEquiv S l).symm δ : l.group) : SL(2, ℝ)) • w = δ.val w
      rw [← sourceDeckLiftEquiv_action, MulEquiv.apply_symm_apply]
  have hi := Metric.isGLB_infDist (x := z)
    (show (MulAction.orbit l.group w).Nonempty from ⟨w, MulAction.mem_orbit_self w⟩)
  rw [hr] at hi
  exact hi.csInf_eq (Set.range_nonempty _)

/-- The original intrinsic point sent to its actual full orbit. -/
def sourceOrbit (p : S.Point) : OrbitSurface l.group :=
  OrbitSurface.projection l.group (S.surjective_on_domain p).choose

@[simp] theorem sourceOrbit_project {z : ℍ} (hz : z ∈ S.domain) :
    sourceOrbit S l (S.project z) = OrbitSurface.projection l.group z := by
  let q := S.surjective_on_domain (S.project z)
  exact (source_projection_eq_iff S l q.choose_spec.1 hz).mp q.choose_spec.2

theorem sourceOrbit_isometry : Isometry (sourceOrbit S l) := by
  apply Isometry.of_dist_eq
  intro p q
  obtain ⟨z, hz, rfl⟩ := S.surjective_on_domain p
  obtain ⟨w, hw, rfl⟩ := S.surjective_on_domain q
  rw [sourceOrbit_project S l hz, sourceOrbit_project S l hw]
  exact (source_dist_projection S l hz hw).symm

theorem sourceOrbit_range : range (sourceOrbit S l) = imageDomain l.group S.domain := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨z, hz, rfl⟩ := S.surjective_on_domain q
    exact ⟨z, hz, (sourceOrbit_project S l hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨S.project z, sourceOrbit_project S l hz⟩

local instance sourceOrbitDeckFree : IsCancelSMul l.group ℍ := source_lift_free S l

theorem sourceOrbit_closedEmbedding : Topology.IsClosedEmbedding (sourceOrbit S l) :=
  ⟨(sourceOrbit_isometry S l).isEmbedding,
    sourceOrbit_range S l ▸ imageDomain_closed l.group S.domain
      (source_invariant S l) S.domain_closed⟩

/-- The same original surface, on the exact convex orbit subspace. -/
def sourceOrbitEquiv : S.Point ≃ᵢ Space l.group S.domain where
  toEquiv := Equiv.ofBijective
    (fun q => ⟨sourceOrbit S l q, sourceOrbit_range S l ▸ mem_range_self q⟩)
    ⟨fun _ _ h => (sourceOrbit_isometry S l).injective (congrArg Subtype.val h), by
      intro p
      have hp : p.val ∈ range (sourceOrbit S l) := by
        rw [sourceOrbit_range S l]
        exact p.property
      obtain ⟨q, hq⟩ := hp
      exact ⟨q, Subtype.ext hq⟩⟩
  isometry_toFun := fun p q => (sourceOrbit_isometry S l).edist_eq p q

@[simp] theorem sourceOrbitEquiv_project {z : ℍ} (hz : z ∈ S.domain) :
    sourceOrbitEquiv S l (S.project z) = restrictedProjection l.group S.domain ⟨z, hz⟩ :=
  Subtype.ext (sourceOrbit_project S l hz)

def sourceOrbitMap : C(S.Point, OrbitSurface l.group) :=
  ⟨sourceOrbit S l, (sourceOrbit_isometry S l).continuous⟩

def sourceOrbitLoop (f : ClosedLoop S.Point) : ClosedLoop (OrbitSurface l.group) :=
  ClosedLoop.postcompose f (sourceOrbitMap S l)

@[simp] theorem sourceOrbitLoop_length (f : ClosedLoop S.Point) :
    (sourceOrbitLoop S l f).length = f.length := by
  simp only [ClosedLoop.length, eVariationOn, sourceOrbitLoop, ClosedLoop.postcompose, sourceOrbitMap,
    ContinuousMap.comp_apply, ContinuousMap.coe_mk, (sourceOrbit_isometry S l).edist_eq]

theorem sourceOrbitLoop_simple_iff (f : ClosedLoop S.Point) :
    (sourceOrbitLoop S l f).Simple ↔ f.Simple := by
  constructor
  · intro h s hs t ht he
    exact h hs ht (congrArg (sourceOrbit S l) he)
  · intro h s hs t ht he
    exact h hs ht ((sourceOrbit_isometry S l).injective he)

theorem sourceOrbitLoop_unoriented {f g : ClosedLoop S.Point} (h : f.UnorientedFreelyHomotopic g) :
    (sourceOrbitLoop S l f).UnorientedFreelyHomotopic (sourceOrbitLoop S l g) := by
  rcases h with h | h
  · exact Or.inl (ClosedLoop.homotopy_postcompose h (sourceOrbitMap S l))
  · exact Or.inr (ClosedLoop.homotopy_postcompose h (sourceOrbitMap S l))

theorem sourceOrbit_primitiveLoop (B : BorderedGeometry.{u,v})
    (m : SL2Lift (sourceDeck B.surface)) (γ : B.curves.Primitive) :
    let := source_lift_discrete B.surface m
    let := source_lift_free B.surface m
    sourceOrbitLoop B.surface m (primitiveLoop B γ) =
      FreeLoops.primitiveLoop m.group (axisToSL B.surface m (B.curves.representative γ)) := by
  dsimp only
  apply ClosedLoop.ext_map
  ext t
  exact sourceOrbit_project B.surface m ((B.curves.representative γ).in_domain _)

end WP.V5.Stage1.BorderedClassics
