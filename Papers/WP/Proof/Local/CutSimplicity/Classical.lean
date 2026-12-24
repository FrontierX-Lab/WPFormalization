import Papers.WP.Proof.Local.FullWordCut.TupleFixed
import Papers.WP.Proof.Geometry.SourceQuotientLocalIsometry
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing

/-! One ordinary local geodesic-boundary fact, separate from all word,
filling, slot-counting and probabilistic deductions. This precise formulation
is a derived metric/covering specialization of Martelli (2013), Def1.12,
Thm1.13/Cor1.14 (printed52), local-isometry extension (printed49,53), geodesic
uniqueness (Thm2.7, printed11) and closed-geodesic class uniqueness
(Prop1.14, printed72). It is not a quotation of a single numbered theorem.
The source quotient, primitive catalog and intrinsic local isometry are the
same actual ones. Region data excludes a degenerate boundary-only image.
See SOURCES.md for the full local-halfspace derivation and source caveat. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Metric
open scoped UpperHalfPlane
namespace WP.V5.Local.CutSimplicity.Classical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem deck_maps_frontier (S : QuotientSurface.{u}) (d : S.Γ)
    {x : ℍ} (hx : x ∈ frontier S.domain) : d.val x ∈ frontier S.domain := by
  have hDom : d.val.toHomeomorph '' S.domain = S.domain := by
    apply Subset.antisymm
    · rintro _ ⟨w,hw,rfl⟩
      exact S.invariant d w hw
    · intro w hw
      exact ⟨d.val.symm w, S.invariant d⁻¹ w hw,d.val.apply_symm_apply w⟩
  have hFront := d.val.toHomeomorph.image_frontier S.domain
  rw [hDom] at hFront
  exact hFront ▸ mem_image_of_mem d.val.toHomeomorph hx

/-- A distinct actual geodesic meeting an actual geodesic boundary enters
the intrinsic open side. Repeated formal germs are allowed. No carrier,
word, curve count, budget, orbital identity or local law occurs here. -/
theorem ambient_boundary_crossing (B : BorderedGeometry.{u,v})
    (hc : B.surface.domain = univ) (Q : IntrinsicPiece B) (RG : IntrinsicRegionData B Q)
    (γ : B.curves.Primitive) (j : Fin Q.model.boundaries)
    (hne : γ ≠ Q.primitiveProjection (Q.boundary.curve j))
    (hmeet : (B.curves.trace γ ∩
      B.curves.trace (Q.primitiveProjection (Q.boundary.curve j))).Nonempty) :
    (B.curves.trace γ ∩ (Q.point '' intrinsicInterior Q.model)).Nonempty := by
  let S := Q.model.surface
  let β := Q.boundary.curve j
  let α := Q.primitiveProjection β
  let a := Q.model.curves.representative β
  let b := B.curves.representative α
  let c := B.curves.representative γ
  obtain ⟨p,hγ,hα⟩ := hmeet
  have hpF : p ∈ frontier (Q.point '' intrinsicInterior Q.model) := by
    rw [RG.frontier_image]
    exact mem_iUnion.mpr ⟨j,hα⟩
  have hInterior : (interior S.domain).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    simp [WP.External.ShortFillingGeometry.intrinsicInterior,show interior Q.model.surface.domain = ∅ from h] at hpF
  have hFront : range a.axis ⊆ frontier S.domain := by
    rintro _ ⟨t,rfl⟩
    have ht : S.project (a.axis t) ∈ intrinsicBoundary Q.model := by
      rw [← Q.boundary.cover]
      exact mem_iUnion.mpr ⟨j,mem_image_of_mem _ (mem_range_self t)⟩
    obtain ⟨w,hw,heq⟩ := ht
    have hwD : w ∈ S.domain := S.domain_closed.closure_eq ▸ frontier_subset_closure hw
    obtain ⟨d,hd⟩ := (S.fibers w hwD (a.axis t) (a.in_domain t)).mp heq
    exact hd ▸ deck_maps_frontier S d hw
  obtain ⟨_,⟨t, rfl⟩, ht⟩ := hα
  obtain ⟨_,⟨v, rfl⟩, hv⟩ := hγ
  have hps : B.surface.project (c.axis v) = B.surface.project (b.axis t) := hv.trans ht.symm
  obtain ⟨d, hd⟩ := (B.surface.fibers (c.axis v) (c.in_domain v)
    (b.axis t) (b.in_domain t)).mp hps
  obtain ⟨phase,reverse,hAxis⟩ := Q.axis_map β
  let φ (w : ℝ) := if reverse then phase-w else phase+w
  let s := if reverse then phase-t else t-phase
  have hs : φ s = t := by
    cases reverse <;> simp [φ,s]
  have hφDist (w : ℝ) : dist (φ w) t = dist w s := by
    rw [← hs, Real.dist_eq, Real.dist_eq]
    cases reverse <;> simp only [φ,Bool.false_eq_true,ite_false,ite_true]
    · congr 1; ring
    · convert abs_sub_comm s w using 1
      congr 1
      ring
  have hAxis' (w : ℝ) : Q.point (S.project (a.axis w)) = B.surface.project (b.axis (φ w)) :=
    hAxis w
  have htInt : b.axis t ∈ interior B.surface.domain := by simp [hc]
  obtain ⟨r,E,hr,hE,hAgree⟩ := S.local_ambient_lift_isometry B.surface Q.point Q.local_isometry
    hInterior (a.in_domain s) htInt (by rw [hAxis',hs])
  obtain ⟨R,hR,_,hProj,_⟩ := B.surface.local_area (b.axis t) htInt
  let ε := min r R / 2
  have hε : 0 < ε := half_pos (lt_min hr hR)
  have hCompare (w : ℝ) (hw : dist w s < min r R) :
      E (a.axis w) = b.axis (φ w) := by
    have hSource : a.axis w ∈ ball (a.axis s) r := by
      rw [mem_ball,a.isometry.dist_eq]
      exact hw.trans_le (min_le_left _ _)
    have hLeft : E (a.axis w) ∈ ball (b.axis t) R := by
      rw [mem_ball,← hE,E.isometry.dist_eq,a.isometry.dist_eq]
      exact hw.trans_le (min_le_right _ _)
    have hRight : b.axis (φ w) ∈ ball (b.axis t) R := by
      rw [mem_ball,b.isometry.dist_eq,hφDist]
      exact hw.trans_le (min_le_right _ _)
    apply dist_eq_zero.mp
    rw [← hProj _ hLeft _ hRight]
    have hp := hAgree (show a.axis w ∈ ball (a.axis s) r ∩ S.domain from
      ⟨hSource,a.in_domain w⟩)
    change B.surface.project (E (a.axis w)) = Q.point (S.project (a.axis w)) at hp
    rw [hp,hAxis',dist_self]
  have hs' : dist (s + ε) s < min r R := by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos hε]
    exact half_lt_self (lt_min hr hR)
  have hTwo : E (a.axis s) ≠ E (a.axis (s+ε)) := by
    intro he
    have hh := a.isometry.injective (E.injective he)
    linarith only [hh,hε]
  have hLines : range (fun w => E (a.axis w)) = range b.axis := by
    apply line_range_eq_of_two_points _ _ (E.isometry.comp a.isometry) b.isometry hTwo
      (mem_range_self s) (mem_range_self (s+ε))
    · exact ⟨t,hE.symm⟩
    · exact ⟨φ (s+ε),(hCompare (s+ε) hs').symm⟩
  let other (w : ℝ) := E.symm (d.val (c.axis w))
  have hOther : Isometry other := E.symm.isometry.comp (d.val.isometry.comp c.isometry)
  have hMeet : a.axis s ∈ range other := ⟨v, by
    dsimp [other]
    rw [hd, ← hE, E.symm_apply_apply]⟩
  have hDistinct : range a.axis ≠ range other := by
    intro h
    apply hne
    apply (B.curves.eq_of_axis_range_eq_translated α γ d ?_).symm
    calc
      range (fun w => d.val (c.axis w)) = E '' range other := by
        rw [← Set.range_comp]
        apply congrArg range
        funext w
        exact (E.apply_symm_apply (d.val (c.axis w))).symm
      _ = range b.axis := by rw [← h, ← Set.range_comp]; exact hLines
  obtain ⟨z,hz,hzI,hzR⟩ := exists_crossing_point_in_neighborhood S.domain S.domain_convex
    S.domain_closed hInterior a.axis other a.isometry hOther hFront hDistinct
    (mem_range_self s) hMeet (ball (a.axis s) r) isOpen_ball (mem_ball_self hr)
  have hzEq := hAgree (show z ∈ ball (a.axis s) r ∩ S.domain from ⟨hzR, interior_subset hzI⟩)
  change B.surface.project (E z) = Q.point (S.project z) at hzEq
  refine ⟨Q.point (S.project z),?_,mem_image_of_mem _ (mem_image_of_mem _ hzI)⟩
  obtain ⟨w,rfl⟩ := hz
  rw [← hzEq]
  change B.surface.project (E (E.symm (d.val (c.axis w)))) ∈ B.curves.trace γ
  rw [E.apply_symm_apply]
  have hwD := c.in_domain w
  rw [← (B.surface.fibers _ hwD _ (B.surface.invariant d _ hwD)).mpr ⟨d,rfl⟩]
  exact mem_image_of_mem _ (mem_range_self w)

end WP.V5.Local.CutSimplicity.Classical
