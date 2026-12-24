import Papers.WP.Proof.Local.JointCarrierTopology.Euler
import Papers.WP.Proof.Geometry.PackingLocalArea
import Papers.WP.Proof.Critical.ShortConfigurationRecordingPieceCut

noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
namespace WP.V5.Stage1.JointTopology
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.Critical.ShortConfiguration

lemma piece_image_proper_of_euler_lt (B : BorderedGeometry.{u,v}) (Q : IntrinsicPiece B)
    (D : IntrinsicRegionData B Q) (hEuler : Q.model.negativeEuler<B.negativeEuler) :
    Q.point '' intrinsicInterior Q.model≠univ := by
  intro hwhole
  have harea : B.surface.area univ=Q.model.surface.area univ := by
    rw [←D.area_image,hwhole]
  have he:=negativeEuler_eq_of_area_eq B Q.model harea
  omega

/-- Empty formal boundary would make the genuine nonempty open image
clopen in the complete connected source. No cusp/perimeter proxy is used. -/
lemma piece_boundaries_pos_of_proper (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (Q : IntrinsicPiece B) (D : IntrinsicRegionData B Q)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty)
    (hproper : Q.point '' intrinsicInterior Q.model≠univ) : 0<Q.model.boundaries := by
  have hsurj : Function.Surjective B.surface.project := by
    intro p
    obtain ⟨z,_hz,he⟩:=B.surface.surjective_on_domain p
    exact ⟨z,he⟩
  have hconn : IsPreconnected (univ : Set B.surface.Point) := by
    rw [←hsurj.range_eq]
    exact isPreconnected_range (B.surface.continuous_project hc)
  let _ : PreconnectedSpace B.surface.Point:=preconnectedSpace_iff_univ.mpr hconn
  by_contra hzero
  have hz : Q.model.boundaries=0:=by omega
  have hf : frontier (Q.point '' intrinsicInterior Q.model)=∅ := by
    rw [D.frontier_image]
    ext p
    simp [hz]
  exact hproper ((isClopen_iff_frontier_eq_empty.mpr hf).eq_univ hne)

theorem piece_proper_and_boundary_of_physical_area (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain=univ) (Q : IntrinsicPiece B) (D : IntrinsicRegionData B Q)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty) (A : ℝ)
    (hArea : Q.model.surface.area univ≤ENNReal.ofReal A) (hlarge : eulerCap A<B.negativeEuler) :
    Q.point '' intrinsicInterior Q.model≠univ ∧ 0<Q.model.boundaries := by
  have hm:=negativeEuler_le_of_physical_area Q.model A hArea
  have hp:=piece_image_proper_of_euler_lt B Q D (hm.trans_lt hlarge)
  exact ⟨hp,piece_boundaries_pos_of_proper B hc Q D hne hp⟩

/-- The threshold depends only on the physical area cap and is fixed
before the source genus/cusps and the chosen actual piece. -/
theorem piece_large_genus_from_area (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (Q : IntrinsicPiece B) (D : IntrinsicRegionData B Q)
    (hne : (Q.point '' intrinsicInterior Q.model).Nonempty)
    (A : ℝ) (hArea : Q.model.surface.area univ≤ENNReal.ofReal A)
    (g : ℕ) (hg : B.genus=g) (hclosedBoundary : B.boundaries=0)
    (hlarge : eulerCap A+2<g) :
    Q.point '' intrinsicInterior Q.model≠univ ∧ 0<Q.model.boundaries ∧ Q.model.genus+Q.model.boundaries<g := by
  have hB:=B.euler_eq
  have hE : eulerCap A<B.negativeEuler:=by omega
  obtain ⟨hp,hk⟩:=piece_proper_and_boundary_of_physical_area B hc Q D hne A hArea hE
  have htop:=topology_bounds_of_physical_area Q.model A hArea
  exact ⟨hp,hk,by omega⟩

end WP.V5.Stage1.JointTopology
