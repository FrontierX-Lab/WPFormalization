import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Presentation
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.BallMetricRigidity

/-! On its genuine interior an intrinsic piece has open local charts
over its original ambient quotient. No injectivity on distinct formal
boundary germs is used. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set Metric _root_.Topology
open scoped UpperHalfPlane
universe u v

namespace WP.V5.Stage1.IntrinsicCompletion

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {B : BorderedGeometry.{u,v}} (P : IntrinsicPiece B)

theorem intrinsic_piece_point_continuous : Continuous P.point := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨r,hr,hIso⟩ := P.local_isometry x
  have hLip : LipschitzOnWith 1 P.point (ball x r) := by
    intro a ha b hb
    rw [edist_dist,edist_dist,ENNReal.coe_one,one_mul,hIso a ha b hb]
  exact hLip.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))

/-- The restriction of the actual local isometry to its genuine interior
is open into the complete ambient quotient. Each metric chart map
extends to a global isometry of the actual hyperbolic plane. -/
theorem intrinsic_piece_interior_isOpenMap (hC : B.surface.domain = univ) :
    IsOpenMap (fun p : intrinsicInterior P.model => P.point p.val) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨z,hz,hzp⟩ := p.property
  have hz' : z ∈ P.model.surface.domain := interior_subset hz
  obtain ⟨rZ,hrZ,_,hZIso,_⟩ := P.model.surface.local_area z hz
  obtain ⟨rI,hrI,hIB⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  obtain ⟨rP,hrP,hPIso⟩ := P.local_isometry p.val
  obtain ⟨rU,hrU,hUB⟩ := Metric.isOpen_iff.mp hU p hp
  obtain ⟨w,hw,hWp⟩ := B.surface.surjective_on_domain (P.point p.val)
  have hw' : w ∈ interior B.surface.domain := by rw [hC,interior_univ]; trivial
  obtain ⟨rW,hrW,hWSub,hWIso,_⟩ := B.surface.local_area w hw'
  let r := min (min rZ rI) (min rW (min rP rU))
  have hr : 0 < r := lt_min (lt_min hrZ hrI) (lt_min hrW (lt_min hrP hrU))
  have hrZ' : r ≤ rZ := (min_le_left _ _).trans (min_le_left _ _)
  have hrI' : r ≤ rI := (min_le_left _ _).trans (min_le_right _ _)
  have hrW' : r ≤ rW := (min_le_right _ _).trans (min_le_left _ _)
  have hrP' : r ≤ rP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrU' : r ≤ rU := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hZSub := (ball_subset_ball hrI').trans hIB
  have hZR (x : ball z r) : dist (P.model.surface.project x.val) p.val < r := by
    rw [←hzp]
    exact (quotient_project_dist_le P.model.surface
      (interior_subset (hZSub x.property)) hz').trans_lt x.property
  let e := quotient_ball_isometry B.surface hw
    ((ball_subset_ball hrW').trans hWSub)
    (fun a ha b hb => hWIso a (ball_subset_ball hrW' ha) b (ball_subset_ball hrW' hb))
  let F (x : ball z r) : ball (B.surface.project w) r :=
    ⟨P.point (P.model.surface.project x.val), by
      rw [mem_ball,hWp,hPIso _ ((hZR x).trans_le hrP') _ (mem_ball_self hrP)]
      exact hZR x⟩
  let G (x : ball z r) : ℍ := (e.symm (F x)).val
  have hG : Isometry G := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e.symm (F x)) (e.symm (F y)) = dist x y
    rw [e.symm.isometry.dist_eq]
    change dist (P.point (P.model.surface.project x.val))
      (P.point (P.model.surface.project y.val)) = dist x.val y.val
    rw [hPIso _ ((hZR x).trans_le hrP') _ ((hZR y).trans_le hrP')]
    exact hZIso _ (ball_subset_ball hrZ' x.property) _ (ball_subset_ball hrZ' y.property)
  obtain ⟨R,hR⟩ := hyperbolic_isometry_extends_open isOpen_ball G hG
  have hImage : range G = R '' ball z r := by
    apply Subset.antisymm
    · rintro _ ⟨p,rfl⟩
      exact ⟨p.val,p.property,hR p⟩
    · rintro _ ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,(hR ⟨p,hp⟩).symm⟩
  have hGOpen : IsOpen (range G) := hImage.symm ▸ R.toHomeomorph.isOpenMap _ isOpen_ball
  let Y := B.surface.project '' range G
  have hYo : IsOpen Y := complete_surface_project_isOpenMap B.surface hC _ hGOpen
  have hGproj (x : ball z r) :
      B.surface.project (G x) = P.point (P.model.surface.project x.val) := by
    change B.surface.project ((e.symm (F x)).val) = _
    have he := congrArg Subtype.val (e.apply_symm_apply (F x))
    change B.surface.project ((e.symm (F x)).val) = _ at he
    exact he
  have hy : P.point p.val ∈ Y := by
    let q : ball z r := ⟨z,mem_ball_self hr⟩
    exact ⟨G q,mem_range_self _,(hGproj q).trans (congrArg P.point hzp)⟩
  have hYSub : Y ⊆ (fun p : intrinsicInterior P.model => P.point p.val) '' U := by
    rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
    let a : intrinsicInterior P.model := ⟨P.model.surface.project t.val,⟨t.val,hZSub t.property,rfl⟩⟩
    have ha : a ∈ U := hUB ((hZR t).trans_le hrU')
    exact ⟨a,ha,(hGproj t).symm⟩
  exact Filter.mem_of_superset (hYo.mem_nhds hy) hYSub

end WP.V5.Stage1.IntrinsicCompletion
