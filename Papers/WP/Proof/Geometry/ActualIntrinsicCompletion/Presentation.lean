import Papers.WP.Proof.External.ShortFillingGeometry
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber
import Papers.WP.Proof.Geometry.ActualFiniteCutGeodesicConvexity
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-! Consequences of the original quotient presentation. Compact balls and
interior density use the actual quotient distance and deck action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped UpperHalfPlane

namespace WP.V5.Stage1.IntrinsicCompletion

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

variable (S : QuotientSurface)

theorem quotient_project_dist_le {z w : ℍ} (hz : z ∈ S.domain) (hw : w ∈ S.domain) :
    dist (S.project z) (S.project w) ≤ dist z w := by
  rw [S.quotient_distance z hz w hw]
  have hLower : BddBelow (range fun g : S.Γ => dist z (g.val w)) :=
    ⟨0,by rintro _ ⟨g,rfl⟩; exact dist_nonneg⟩
  exact (csInf_le hLower (mem_range_self (1:S.Γ))).trans_eq (by simp)

theorem quotient_project_lipschitzOn : LipschitzOnWith 1 S.project S.domain := by
  intro z hz w hw
  rw [edist_dist,edist_dist,ENNReal.coe_one,one_mul]
  exact ENNReal.ofReal_le_ofReal (quotient_project_dist_le S hz hw)

theorem quotient_dist_attained {z w : ℍ} (hz : z ∈ S.domain) (hw : w ∈ S.domain) :
    ∃ g : S.Γ, dist (S.project z) (S.project w) = dist z (g.val w) := by
  classical
  let E := {g : S.Γ | dist z (g.val w) ≤ dist z w}
  have hE : E.Finite := by
    apply (S.proper_orbit w (dist w z + dist z w)).subset
    intro g hg
    exact (dist_triangle w z (g.val w)).trans (add_le_add le_rfl hg)
  have hN : hE.toFinset.Nonempty := ⟨1,hE.mem_toFinset.mpr (by simp [E])⟩
  obtain ⟨g,hg,hMin⟩ := hE.toFinset.exists_min_image (fun g => dist z (g.val w)) hN
  refine ⟨g,?_⟩
  rw [S.quotient_distance z hz w hw]
  have hgl : dist z (g.val w) ≤ dist z w := hE.mem_toFinset.mp hg
  apply le_antisymm (csInf_le ⟨0,by rintro _ ⟨d,rfl⟩; exact dist_nonneg⟩ (mem_range_self g))
  apply le_csInf (range_nonempty _)
  rintro _ ⟨d,rfl⟩
  by_cases hd : d ∈ E
  · exact hMin d (hE.mem_toFinset.mpr hd)
  · exact hgl.trans (le_of_lt (lt_of_not_ge hd))

theorem quotient_project_closedBall {z : ℍ} (hz : z ∈ S.domain) (r : ℝ) :
    S.project '' (S.domain ∩ closedBall z r) = closedBall (S.project z) r := by
  apply Subset.antisymm
  · rintro _ ⟨w,⟨hw,hr⟩,rfl⟩
    exact mem_closedBall.mpr ((quotient_project_dist_le S hw hz).trans hr)
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := S.surjective_on_domain p
    obtain ⟨g,hg⟩ := quotient_dist_attained S hz hw
    have hgw := S.invariant g w hw
    refine ⟨g.val w,⟨hgw,?_⟩,((S.fibers w hw (g.val w) hgw).mpr ⟨g,rfl⟩).symm⟩
    apply mem_closedBall.mpr
    rw [dist_comm,←hg]
    rw [dist_comm (S.project z) (S.project w)]
    exact hp

theorem quotient_project_ball {z : ℍ} (hz : z ∈ S.domain) {r : ℝ}
    (hBall : ball z r ⊆ S.domain) :
    S.project '' ball z r = ball (S.project z) r := by
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    exact mem_ball.mpr ((quotient_project_dist_le S (hBall hw) hz).trans_lt hw)
  · intro p hp
    obtain ⟨w,hw,rfl⟩ := S.surjective_on_domain p
    obtain ⟨g,hg⟩ := quotient_dist_attained S hz hw
    have hgw := S.invariant g w hw
    refine ⟨g.val w,?_ ,((S.fibers w hw (g.val w) hgw).mpr ⟨g,rfl⟩).symm⟩
    apply mem_ball.mpr
    rw [dist_comm,←hg]
    rw [dist_comm (S.project z) (S.project w)]
    exact hp

theorem quotient_surface_proper : ProperSpace S.Point := by
  constructor
  intro p r
  obtain ⟨z,hz,rfl⟩ := S.surjective_on_domain p
  rw [←quotient_project_closedBall S hz]
  exact ((isCompact_closedBall z r).inter_left S.domain_closed).image_of_continuousOn
    ((quotient_project_lipschitzOn S).continuousOn.mono inter_subset_left)

theorem actual_geodesicallyConvex_interior (C : Set ℍ) (hC : GeodesicallyConvex C) :
    GeodesicallyConvex (interior C) := by
  apply geodesicallyConvex_of_klein_convex
  have hImg : klein '' interior C = interior (klein '' C) := by
    apply Subset.antisymm (klein_chart_openEmbedding.isOpenMap.image_interior_subset C)
    intro w hw
    obtain ⟨z,_,rfl⟩ := interior_subset hw
    refine ⟨z,?_ ,rfl⟩
    rw [←preimage_interior_klein_image]
    exact hw
  rw [hImg]
  exact (convex_klein_image C hC).interior

theorem quotient_interior_invariant (g : S.Γ) {z : ℍ} (hz : z ∈ interior S.domain) :
    g.val z ∈ interior S.domain := by
  have hImg : g.val '' S.domain ⊆ S.domain := by rintro _ ⟨x,hx,rfl⟩; exact S.invariant g x hx
  exact interior_mono hImg (g.val.toHomeomorph.isOpenMap.image_interior_subset _ ⟨z,hz,rfl⟩)

theorem quotient_intrinsicInterior_isOpen (B : BorderedGeometry) :
    IsOpen (intrinsicInterior B) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  refine ⟨r,hr,?_⟩
  rw [←quotient_project_ball B.surface (interior_subset hz) (hBall.trans interior_subset)]
  exact image_mono hBall

theorem quotient_intrinsicInterior_dense (B : BorderedGeometry)
    (hI : (intrinsicInterior B).Nonempty) :
    Dense (intrinsicInterior B) := by
  obtain ⟨_,o,ho,_⟩ := hI
  have hD := WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain B.surface.domain
    B.surface.domain_closed B.surface.domain_convex o ho
  intro x
  obtain ⟨z,hz,rfl⟩ := B.surface.surjective_on_domain x
  have hz' : z ∈ closure (interior B.surface.domain) := hD.symm ▸ hz
  exact (((quotient_project_lipschitzOn B.surface).continuousOn z hz).mono
    interior_subset).mem_closure_image hz'

theorem quotient_boundary_eq_compl_interior (B : BorderedGeometry) :
    intrinsicBoundary B = (intrinsicInterior B)ᶜ := by
  have hf := B.surface.domain_closed.frontier_eq
  ext p
  constructor
  · rintro ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    obtain ⟨g,hg⟩ := (B.surface.fibers w (interior_subset hw) z
      (B.surface.domain_closed.frontier_subset hz)).mp he
    exact disjoint_interior_frontier.le_bot ⟨hg ▸ quotient_interior_invariant B.surface g hw,hz⟩
  · intro hp
    obtain ⟨z,hz,rfl⟩ := B.surface.surjective_on_domain p
    exact ⟨z,by rw [hf]; exact ⟨hz,fun h => hp ⟨z,h,rfl⟩⟩,rfl⟩


/-- The local projection ball is a metric identification with the entire
corresponding quotient ball, under the exact local isometry field. -/
def quotient_ball_isometry {z : ℍ} (hz : z ∈ S.domain) {r : ℝ}
    (hSub : ball z r ⊆ S.domain) (hIso : IsometryOn S.project (ball z r)) :
    ball z r ≃ᵢ ball (S.project z) r := by
  let f (x : ball z r) : ball (S.project z) r := ⟨S.project x.val,
    quotient_project_ball S hz hSub ▸ mem_image_of_mem _ x.property⟩
  have hf : Isometry f := Isometry.of_dist_eq fun x y => hIso x x.property y y.property
  have hs : Function.Surjective f := by
    intro q
    have hq : q.val ∈ S.project '' ball z r := by
      rw [quotient_project_ball S hz hSub]
      exact q.property
    obtain ⟨x,hx,he⟩ := hq
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  exact ⟨Equiv.ofBijective f ⟨hf.injective,hs⟩,hf⟩

@[simp] theorem quotient_ball_isometry_apply {z : ℍ} (hz : z ∈ S.domain) {r : ℝ}
    (hSub : ball z r ⊆ S.domain) (hIso : IsometryOn S.project (ball z r)) (x : ball z r) :
    ((quotient_ball_isometry S hz hSub hIso x : ball (S.project z) r) : S.Point) = S.project x.val := rfl

theorem complete_surface_project_isOpenMap (hC : S.domain = univ) : IsOpenMap S.project := by
  intro U hU
  rw [Metric.isOpen_iff]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨r,hr,?_⟩
  have hSub : ball x r ⊆ S.domain := hC.symm ▸ subset_univ _
  rw [←quotient_project_ball S (hSub (mem_ball_self hr)) hSub]
  exact image_mono hB

end WP.V5.Stage1.IntrinsicCompletion
