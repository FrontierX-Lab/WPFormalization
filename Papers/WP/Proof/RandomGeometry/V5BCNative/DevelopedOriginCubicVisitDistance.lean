import Papers.WP.Proof.Geometry.KleinSegmentDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOpenMarkedWindows
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginSeamDistance

/-! Metric control of an original cubic-to-cubic red visit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet

/-- Every point of the same physical open cubic-to-cubic visit is within
the Proposition 39 edge-length bound of each actual lifted endpoint.
Metric additivity also records the path length along this visit. -/
theorem finiteOrigin_open_cubic_visit_dist_lt_two_log (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v w : Vertex (.inl t.val)) (j k : Fin 3)
    (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group)
    (ab ef : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab)
    (hW : vertexAngles (.inl t.val) w = some ef)
    (ε : ℝ) (hε : 0 < ε) (hab : ε ≤ ab.1 ∧ ε ≤ ab.2 ∧ ε ≤ Real.pi-(ab.1+ab.2))
    (hef : ε ≤ ef.1 ∧ ε ≤ ef.2 ∧ ε ≤ Real.pi-(ef.1+ef.2))
    (z : ℍ) (hz : z ∈ finiteOriginOpenDualEdge t R v w d) :
    ∃ p q : ℍ, klein p = finiteOriginKleinDualCenter t R (v,d) ∧
      klein q = finiteOriginKleinDualCenter t R (w,d) ∧
      dist p z + dist z q = dist p q ∧ dist p q < 2*Real.log (Real.pi/ε) := by
  have hv := (actual_finite_atlas_plane_eq_dual_support t R (v,d)).2.2
  have hw := (actual_finite_atlas_plane_eq_dual_support t R (w,d)).2.2
  simp only [hV] at hv
  simp only [hW] at hw
  obtain ⟨a,ha₁,ha₂,ha⟩ := hv
  obtain ⟨b,hb₁,hb₂,hb⟩ := hw
  let p := ((d:SL(2,ℝ))*finiteOriginKleinChart t R v) • a
  let q := ((d:SL(2,ℝ))*finiteOriginKleinChart t R w) • b
  have hChord : klein z ∈ segment ℝ (klein p) (klein q) := by
    rw [←ha,←hb]
    exact hz.1
  refine ⟨p,q,ha.symm,hb.symm,dist_add_dist_of_mem_klein_segment p q z hChord,?_⟩
  have hChart (u : Vertex (.inl t.val)) (x : ℍ) :
      finiteOriginKleinChart t R u • x = R.geometry.atlas.chart u • x := by
    change (QuotientGroup.mk (finiteOriginKleinChart t R u):PSL2) • x = _
    rw [finiteOriginKleinChart_mk]
  dsimp only [p,q]
  rw [mul_smul,mul_smul,(isometry_smul ℍ (d:SL(2,ℝ))).dist_eq,hChart,hChart]
  exact actual_adjacent_cubic_origin_points_dist_lt_two_log t R v w ab ef hV hW j k hSide a b
    ⟨ha₁,ha₂⟩ ⟨hb₁,hb₂⟩ ε hε hab hef

end WP.V5.Brownian.BC
