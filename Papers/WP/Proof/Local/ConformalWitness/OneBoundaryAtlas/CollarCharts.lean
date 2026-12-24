import Papers.WP.Proof.Local.ConformalWitness.OneBoundaryAtlas.BoundaryCircle
import Papers.WP.Proof.Geometry.ActualCollarHalfPlaneCharts
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! True charts of the whole actual spine complement, with zero normal
coordinate precisely on the ORIGINAL physical frontier. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.OneBoundaryAtlas

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1 WP.Geometry.HyperbolicCusps

local instance unitPeriodPos : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def cylinderHalfChart (a : ℝ) :
    OpenPartialHomeomorph (AddCircle (1 : ℝ) × Ici (0 : ℝ)) (EuclideanHalfSpace 2) :=
  ((AddCircle.openPartialHomeomorphCoe 1 a).symm.prod
    (Homeomorph.refl (Ici (0 : ℝ))).toOpenPartialHomeomorph).transHomeomorph
      normalFirstHalfPlane

@[simp] theorem cylinderHalfChart_normal (a : ℝ)
    (p : AddCircle (1 : ℝ) × Ici (0 : ℝ)) : (cylinderHalfChart a p).val 0 = p.2.val := rfl

theorem cylinderHalfChart_cover (p : AddCircle (1 : ℝ) × Ici (0 : ℝ)) :
    ∃ a : ℝ, p ∈ (cylinderHalfChart a).source := by
  let y := (AddCircle.equivIco (1 : ℝ) 0 p.1).val
  have hy : (y : AddCircle (1 : ℝ)) = p.1 := AddCircle.coe_equivIco
  let a := y - 1 / 2
  have ha : y ∈ Ioo a (a + 1) := by dsimp [a]; constructor <;> linarith
  have hh := (AddCircle.openPartialHomeomorphCoe 1 a).map_source ha
  change (y : AddCircle (1 : ℝ)) ∈ (AddCircle.openPartialHomeomorphCoe 1 a).target at hh
  rw [hy] at hh
  exact ⟨a, hh, mem_univ _⟩

theorem complement_inclusion_isOpenEmbedding {X : Type} [MetricSpace X]
    (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N) :
    IsOpenEmbedding (Subtype.val : {p : D.region | p.val ∉ N.support} → D.region) :=
  (((N.support_compact.isClosed).preimage continuous_subtype_val).isOpen_compl).isOpenEmbedding_subtypeVal

/-- This lifts a genuine local cylinder chart through the open actual
complement inclusion; the topology on D is its original subtype topology. -/
def actualCollarHalfChart {X : Type} [MetricSpace X] (N : EmbeddedNetwork.{0,0} X)
    (D : NeighborhoodData N) (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1)
    (hC : StrongTrace.SpineCollars D) (a : ℝ) :
    OpenPartialHomeomorph D.region (EuclideanHalfSpace 2) :=
  ((collarCircleHomeomorph N D hcard hC).symm.toOpenPartialHomeomorph.trans
    (cylinderHalfChart a)).lift_openEmbedding (complement_inclusion_isOpenEmbedding N D)

theorem actualCollarHalfChart_cover {X : Type} [MetricSpace X]
    (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N)
    (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1) (hC : StrongTrace.SpineCollars D)
    (p : D.region) (hp : p.val ∉ N.support) :
    ∃ a : ℝ, p ∈ (actualCollarHalfChart N D hcard hC a).source := by
  let q : {p : D.region | p.val ∉ N.support} := ⟨p, hp⟩
  obtain ⟨a, ha⟩ := cylinderHalfChart_cover ((collarCircleHomeomorph N D hcard hC).symm q)
  exact ⟨a, q, ⟨mem_univ _, ha⟩, rfl⟩

theorem actualCollarHalfChart_frontier_iff {X : Type} [MetricSpace X]
    (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N)
    (hcard : Nat.card (D.rotation.BoundaryCycle N) = 1) (hC : StrongTrace.SpineCollars D)
    (a : ℝ) (p : D.region) (hp : p ∈ (actualCollarHalfChart N D hcard hC a).source) :
    (actualCollarHalfChart N D hcard hC a p).val 0 = 0 ↔ p.val ∈ frontier D.region := by
  obtain ⟨q, _, rfl⟩ := hp
  rw [actualCollarHalfChart, OpenPartialHomeomorph.lift_openEmbedding_apply]
  change ((collarCircleHomeomorph N D hcard hC).symm q).2.val = 0 ↔
    q.val.val ∈ frontier D.region
  have h := collarCircle_frontier_iff N D hcard hC
    ((collarCircleHomeomorph N D hcard hC).symm q)
  rw [Homeomorph.apply_symm_apply] at h
  exact h.symm

end WP.V5.Local.ConformalWitness.OneBoundaryAtlas
