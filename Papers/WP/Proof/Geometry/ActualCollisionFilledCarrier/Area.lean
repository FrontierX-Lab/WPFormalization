import Papers.WP.Proof.Geometry.ActualCollisionFilledCarrier.Core
import Papers.WP.Proof.Geometry.CoherentSL.Area

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CollisionCarrier
open WP.V5.Local.ClusterBoundaries
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WordClusters WP.V5.Local.FilledComponent
open WP.V5.Stage1.CoherentLift WP.V5.Local.CoreCover
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (h:DeckRegularity B.surface) (l:SL2Lift (sourceDeck B.surface))
local instance collisionCarrierDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance collisionCarrierFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l

/-- An actual ambient projected subcore has at most the FULL intrinsic
area of the SAME supporting piece. The comparison is proved via the exact
source quotient isometry and local-area measure, never an ambient-restricted
metric or an assumed equality of covering groups. -/
theorem actual_projected_core_area_le_support
    (W:Finset PSL2) (D:WP.V5.Local.BasedCarrier.WordRootFamily (sourceGroup B.surface h) W)
    (P:SupportingPieceClassics B hc) (s:SupportCluster B hc h W D)
    (H:Subgroup PSL2) (hH:interior (coreDomain H)⊆liftedInterior B hc h W D P s) :
    OrbitSurface.area l.group (OrbitSurface.projection l.group '' interior (coreDomain H))≤
      (clusterSupport B hc h W D P s.val s.property).piece.model.surface.area univ := by
  have hsub:OrbitSurface.projection l.group '' interior (coreDomain H)⊆
      sourceIsometry B.surface hc l ⁻¹' filledInterior B hc h W D P s := by
    rintro _ ⟨x,hx,rfl⟩
    change B.surface.project x∈filledInterior B hc h W D P s
    exact hH hx
  have he:OrbitSurface.area l.group
      (sourceIsometry B.surface hc l ⁻¹' filledInterior B hc h W D P s)=
      B.surface.area (filledInterior B hc h W D P s):=
    (sourceIsometry_area B.surface hc l).measure_preimage
      (filledInterior_open B hc h W D P s).measurableSet.nullMeasurableSet
  calc
    _≤B.surface.area (filledInterior B hc h W D P s):=(measure_mono hsub).trans_eq he
    _= _ := (clusterSupport B hc h W D P s.val s.property).region.area_image

/-- Actual Gauss--Bonnet converts a STRICT physical area enlargement over
one pants core into the nonleading topological complexity, without using
perimeter as an area bound or inferring genus from an arbitrary weak tag. -/
lemma complexity_ge_four_of_area_gt_two_pi (Q:BorderedGeometry.{u,v})
    (hq:ENNReal.ofReal (2*Real.pi)<Q.surface.area univ) :
    2≤Q.negativeEuler ∧ 4≤2*Q.genus+Q.cusps+Q.boundaries ∧
      ¬(Q.genus=0 ∧ Q.cusps=2 ∧ Q.boundaries=1) := by
  have hm:2≤Q.negativeEuler := by
    by_contra h
    have hm:Q.negativeEuler≤1:=by omega
    have hreal:(Q.negativeEuler:ℝ)≤1:=by exact_mod_cast hm
    have harea:Q.surface.area univ≤ENNReal.ofReal (2*Real.pi) := by
      rw [Q.gauss_bonnet]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_pos])
    exact (not_lt_of_ge harea) hq
  have he:=Q.euler_eq
  exact ⟨hm,by omega,by omega⟩

end WP.V5.Stage1.CollisionCarrier
