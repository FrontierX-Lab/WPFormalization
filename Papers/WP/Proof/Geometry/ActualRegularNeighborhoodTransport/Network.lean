import Papers.WP.Proof.External.ShortRegularNeighborhoodGeometry
import Mathlib.Topology.MetricSpace.Isometry

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v w
open Set
open scoped Classical
namespace WP.V5.Stage1.NeighborhoodTransport
open WP.Critical.ShortConfiguration

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
  (e : X ≃ᵢ Y) (N : EmbeddedNetwork.{u,w} X)

/-- Transport the ACTUAL finite graph along a genuine isometry equivalence.
Its literal edge type, labels, intervals and every curve parameter survive. -/
def mapNetwork : EmbeddedNetwork.{v,w} Y where
  vertices := N.vertices.image e
  Edge := N.Edge
  start := N.start
  finish := N.finish
  curve a t := e (N.curve a t)
  interval_pos := N.interval_pos
  lipschitz a := by
    intro x y
    change edist (e (N.curve a x)) (e (N.curve a y)) ≤ (1 : ENNReal) * edist x y
    rw [e.isometry.edist_eq]
    exact N.lipschitz a x y
  start_vertex a := Finset.mem_image.mpr ⟨_, N.start_vertex a, rfl⟩
  finish_vertex a := Finset.mem_image.mpr ⟨_, N.finish_vertex a, rfl⟩
  interval_injective a x hx y hy h := N.interval_injective a hx hy (e.injective h)
  interior_avoids a := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ hp
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hp
    exact (N.interior_avoids a).notMem_of_mem_left ⟨t, ht, rfl⟩ (e.injective he ▸ hp)
  interiors_disjoint a b hab := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, he⟩
    exact (N.interiors_disjoint a b hab).notMem_of_mem_left ⟨t, ht, rfl⟩
      ⟨s, hs, e.injective he⟩
  vertices_covered p hp := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨a, ha⟩ := N.vertices_covered q hq
    exact ⟨a, congrArg e ha⟩

theorem mapNetwork_support : (mapNetwork e N).support = e '' N.support := by
  ext y
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, t, ht, rfl⟩
    exact ⟨N.curve a t, mem_iUnion.mpr ⟨a, t, ht, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨a, t, ht, rfl⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨a, t, ht, rfl⟩

theorem mapNetwork_mem_support (x : X) :
    e x ∈ (mapNetwork e N).support ↔ x ∈ N.support := by
  rw [mapNetwork_support]
  exact e.injective.mem_set_image

/-- The SAME actual dart permutation and vertex rotations. -/
def mapRotation (R : NetworkRotation N) : NetworkRotation (mapNetwork e N) where
  successor := R.successor
  start_eq d := congrArg e (R.start_eq d)
  vertex_cycles d f := (R.vertex_cycles d f).trans e.injective.eq_iff.symm

/-- No subdivision, corner interval or reparametrization is inserted. The
literal dart-interval quotient is preserved definitionally. -/
def walkHomeomorph (R : NetworkRotation N) : BoundaryWalkSpace N R ≃ₜ
    BoundaryWalkSpace (mapNetwork e N) (mapRotation e N R) := Homeomorph.refl _

theorem mapped_boundaryWalk (R : NetworkRotation N) (p : BoundaryWalkSpace N R) :
    boundaryWalk (mapNetwork e N) (mapRotation e N R) (walkHomeomorph e N R p) =
      e (boundaryWalk N R p) := by
  induction p using Quot.ind with
  | _ p => rfl

end WP.V5.Stage1.NeighborhoodTransport
