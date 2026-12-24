import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualMarkedEdgeRails
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ProjectedVertexRailGerms
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.ActualVertexDartSeams

/-! Choose one global radial width for the marked actual network strips.
Each zero rail is exactly its original literal dart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.GeodesicNeighborhood

open WP.Critical.ShortConfiguration WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable {N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)} {R : NetworkRotation N}
variable {angle : ∀ p : OrbitSurface Γ, DartAt N p → ℝ}

/-- The original endpoints of every dart are among the marked vertices. -/
theorem dartStart_mem_vertices (d : NetworkDart N) : dartStart N d ∈ N.vertices := by
  obtain ⟨e,b⟩ := d
  cases b
  · exact N.start_vertex e
  · exact N.finish_vertex e

abbrev ActualNetworkVertexRails (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ))
    (R : NetworkRotation N) (a : ∀ p, DartAt N p → ℝ) :=
  ∀ p ∈ N.vertices, ActualVertexRailChart N R p (a p)

abbrev ActualNetworkEdgeRails (C : ActualNetworkVertexRails N R angle) :=
  ∀ e : N.Edge, ActualMarkedEdgeRails (R := R) e
    (angle (dartStart N (e,false))) (angle (dartStart N (e,true)))
    (C _ (N.start_vertex e)) (C _ (N.finish_vertex e))

variable {C : ActualNetworkVertexRails N R angle} (G : ActualNetworkEdgeRails C)

def originalLiftedDartRail (d : NetworkDart N) : C(ℝ × ℝ,ℂ) :=
  (G d.1).strip (!d.2)

def originalDartRailCoordinate (d : NetworkDart N) : I ≃ₜ I :=
  (G d.1).dartCoordinate d.2

def originalDartRailRadius (d : NetworkDart N) (ε : ℝ) : C(I,ℝ) :=
  ⟨fun r => dartSignedRadius (!d.2) (ε*r.val),by
    have h : Continuous (dartSignedRadius (!d.2)) := by
      cases d.2 <;> first | exact continuous_neg | exact continuous_id
    exact h.comp (continuous_const.mul continuous_subtype_val)⟩

/-- There is one positive width in the open original Klein disk for all
of the original dart strips and for both signs of their radial coordinate. -/
theorem exists_projected_network_dart_rail_width :
    ∃ ε > 0, ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
      ‖originalLiftedDartRail G d (s.val,r)‖ < 1 := by
  apply exists_uniform_klein_ribbon_width (originalLiftedDartRail G)
  intro d s
  let t := (originalDartRailCoordinate G d).symm s
  have ht : (originalDartRailCoordinate G d t).val = s.val :=
    congrArg Subtype.val ((originalDartRailCoordinate G d).apply_symm_apply s)
  obtain ⟨z,hz,_⟩ := (G d.1).strip_floor_projects d.2 t
  change (G d.1).strip (!d.2) ((originalDartRailCoordinate G d t).val,0) = _ at hz
  rw [ht] at hz
  change ‖(G d.1).strip (!d.2) (s.val,0)‖ < 1
  rw [hz]
  exact klein_norm_lt_one z

variable (ε : ℝ) (hε : 0 < ε)
variable (hWidth : ∀ (d : NetworkDart N) (s : I) (r : ℝ), |r| < ε →
  ‖originalLiftedDartRail G d (s.val,r)‖ < 1)

include hε in
private theorem originalDartRailRadius_in_width (d : NetworkDart N) (r : I) :
    |originalDartRailRadius d (ε/2) r| < ε := by
  have hH := half_pos hε
  have hB : ε/2*r.val ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left r.property.2 hH.le).trans_eq (mul_one _)
  have hR : 0 ≤ ε/2*r.val := mul_nonneg hH.le r.property.1
  have he : |originalDartRailRadius d (ε/2) r| = ε/2*r.val := by
    obtain ⟨e,b⟩ := d
    cases b <;> simp [originalDartRailRadius,dartSignedRadius,abs_of_nonneg hR]
  rw [he]
  exact hB.trans_lt (half_lt_self hε)

/-- The signed rail of the original dart projected from its actual
Klein chart after a common radial restriction. -/
def projectedNetworkDartRail (d : NetworkDart N) : C(I × I,OrbitSurface Γ) :=
  projectedKleinRail (originalLiftedDartRail G d) (originalDartRailCoordinate G d)
    (originalDartRailRadius d (ε/2))
    (fun p => hWidth d (originalDartRailCoordinate G d p.1) _
      (originalDartRailRadius_in_width ε hε d p.2))

/-- The projected network strip did not change the original boundary walk. -/
theorem projectedNetworkDartRail_floor (d : NetworkDart N) (s : I) :
    projectedNetworkDartRail G ε hε hWidth d (s,0) = dartPoint N (d,s) := by
  obtain ⟨z,hz,hπ⟩ := (G d.1).strip_floor_projects d.2 s
  have hZ : originalDartRailRadius d (ε/2) 0 = 0 := by
    cases d.2 <;> simp [originalDartRailRadius,dartSignedRadius]
  change originalLiftedDartRail G d ((originalDartRailCoordinate G d s).val,0) = klein z at hz
  unfold projectedNetworkDartRail
  rw [projectedKleinRail_eq_projection _ _ _ _ (s,0) z (by rw [hZ]; exact hz), hπ]
  cases d
  rfl

end WP.V5.Stage1.GeodesicNeighborhood
