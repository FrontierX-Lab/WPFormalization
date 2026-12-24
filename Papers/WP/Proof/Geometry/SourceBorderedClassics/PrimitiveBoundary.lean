import Papers.WP.Proof.External.ShortBorderedLoopGeometry
import Papers.WP.Proof.Critical.ShortConfigurationRecordingIntersections
import Papers.WP.Proof.Geometry.SourceCoincidentPrimitiveTraces
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing
import Papers.WP.Proof.Geometry.ActualCoreBoundary.Wall

/-! Original primitive traces and physical boundary classes in the actual
convex source, with no choice of an SL lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.BorderedClassics
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortBorderedLoopGeometry WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CoreBoundary

/-- Distinct primitive traces cannot agree on a whole source line. A compact
axis segment can see only finitely many translates of the other period. -/
theorem source_primitive_trace_injective (B : BorderedGeometry.{u,v}) :
    Function.Injective B.curves.trace := by
  intro γ δ hTrace
  by_contra hne
  let a := B.curves.representative γ
  let b := B.curves.representative δ
  let L (d : B.surface.Γ) (t : ℝ) := d.val (b.axis t)
  let D : Set B.surface.Γ := {d |
    dist (b.axis 0) (d.val (b.axis 0)) ≤ dist (b.axis 0) (a.axis 0) + 1 + b.period}
  let T (d : B.surface.Γ) : Set ℝ := a.axis ⁻¹' range (L d)
  have hD : D.Finite := B.surface.proper_orbit _ _
  have hT (d : B.surface.Γ) : (T d).Subsingleton := by
    intro s hs t ht
    by_contra hst
    have he := line_range_eq_of_two_points (L d) a.axis
      (d.val.isometry.comp b.isometry) a.isometry (a.isometry.injective.ne hst)
      hs ht (mem_range_self s) (mem_range_self t)
    exact hne (B.curves.eq_of_axis_range_eq_translated γ δ d he)
  have hCover : Icc (0 : ℝ) 1 ⊆ ⋃ d ∈ D, T d := by
    intro t ht
    have hp : B.surface.project (a.axis t) ∈ B.curves.trace γ :=
      ⟨_, mem_range_self t, rfl⟩
    rw [hTrace] at hp
    obtain ⟨s, hs, he⟩ := trace_has_period_parameter B δ _ hp
    obtain ⟨d, hd⟩ := (B.surface.fibers (b.axis s) (b.in_domain s)
      (a.axis t) (a.in_domain t)).mp he
    have h1 : dist (a.axis 0) (a.axis t) ≤ 1 := by
      rw [a.isometry.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg ht.1]
      exact ht.2
    have h2 : dist (a.axis t) (d.val (b.axis 0)) ≤ b.period := by
      rw [← hd, d.val.isometry.dist_eq, b.isometry.dist_eq, Real.dist_eq,
        sub_zero, abs_of_nonneg hs.1]
      exact hs.2.le
    have hdd : d ∈ D := by
      change dist (b.axis 0) (d.val (b.axis 0)) ≤ _
      linarith only [h1, h2, dist_triangle (b.axis 0) (a.axis 0) (d.val (b.axis 0)),
        dist_triangle (a.axis 0) (a.axis t) (d.val (b.axis 0))]
    exact mem_iUnion₂.mpr ⟨d, hdd, s, hd⟩
  exact (Icc_infinite (show (0 : ℝ) < 1 by norm_num)).not_finite
    ((hD.biUnion (fun d _ => (hT d).finite)).subset hCover)

private theorem source_deck_frontier_image (S : QuotientSurface.{u}) (d : S.Γ) :
    d.val '' frontier S.domain = frontier S.domain := by
  let e := d.val.toHomeomorph
  have h : e '' S.domain = S.domain := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact S.invariant d x hx
    · intro x hx
      exact ⟨(d⁻¹ : S.Γ).val x, S.invariant d⁻¹ x hx, e.apply_symm_apply x⟩
  change e '' frontier S.domain = _
  rw [e.image_frontier, h]

/-- A complete original primitive that is not wholly interior is exactly an
actual indexed boundary class. -/
theorem source_primitive_interior_or_boundary (B : BorderedGeometry.{u,v})
    (R : BoundaryRealization B) (hInterior : (intrinsicInterior B).Nonempty)
    (γ : B.curves.Primitive) :
    B.curves.trace γ ⊆ intrinsicInterior B ∨ ∃ j, R.curve j = γ := by
  by_cases h : B.curves.trace γ ⊆ intrinsicInterior B
  · exact Or.inl h
  right
  let a := B.curves.representative γ
  let C := B.surface.domain
  obtain ⟨p, ⟨_, ⟨s, rfl⟩, rfl⟩, hp⟩ := not_subset.mp h
  obtain ⟨_, ⟨o, ho, rfl⟩⟩ := hInterior
  have hsFront : a.axis s ∈ frontier C :=
    mem_sdiff_of_mem (B.surface.domain_closed.closure_eq.symm ▸ a.in_domain s)
      (fun hs => hp ⟨a.axis s, hs, rfl⟩)
  have hpB : B.surface.project (a.axis s) ∈ intrinsicBoundary B := ⟨_, hsFront, rfl⟩
  rw [← R.cover] at hpB
  obtain ⟨j, hj⟩ := mem_iUnion.mp hpB
  let b := B.curves.representative (R.curve j)
  obtain ⟨t, _, ht⟩ := trace_has_period_parameter B (R.curve j) _ hj
  obtain ⟨d, hd⟩ := (B.surface.fibers (b.axis t) (b.in_domain t)
    (a.axis s) (a.in_domain s)).mp ht
  let q (r : ℝ) := d.val (b.axis r)
  have hqFront : range q ⊆ frontier C := by
    rintro _ ⟨r, rfl⟩
    have hjB : B.surface.project (b.axis r) ∈ intrinsicBoundary B := by
      rw [← R.cover]
      exact mem_iUnion.mpr ⟨j, _, mem_range_self r, rfl⟩
    obtain ⟨x, hx, he⟩ := hjB
    have hxC : x ∈ C := B.surface.domain_closed.closure_subset (frontier_subset_closure hx)
    obtain ⟨e, he⟩ := (B.surface.fibers x hxC (b.axis r) (b.in_domain r)).mp he
    rw [← source_deck_frontier_image B.surface (d * e)]
    exact ⟨x, hx, congrArg d.val he⟩
  obtain ⟨Q, hQ⟩ := exists_frame_range q (d.val.isometry.comp b.isometry)
  let wall : BoundaryWall C := ⟨range q, Q, hQ.symm, hqFront⟩
  obtain ⟨P, hP⟩ := exists_frame_range a.axis a.isometry
  have hin : range (conjugateAxis P) ⊆ C := hP.symm.subset.trans
    (by rintro _ ⟨r, rfl⟩; exact a.in_domain r)
  obtain ⟨r, hr⟩ := hP.subset (mem_range_self (f := a.axis) s)
  have hrWall : conjugateAxis P r ∈ wall.val := hr.symm ▸ ⟨t, hd⟩
  have hm := geodesic_eq_wall_of_meet C B.surface.domain_convex o ho wall P hin r hrWall
  exact ⟨j, (B.curves.eq_of_axis_range_eq_translated γ (R.curve j) d
    (hm.symm.trans hP.symm)).symm⟩

/-- Both original primitive-boundary fields on the same original source. -/
theorem source_primitiveBoundaryClassics (B : BorderedGeometry.{u,v})
    (R : BoundaryRealization B) (h : (intrinsicInterior B).Nonempty) :
    PrimitiveBoundaryClassics B R where
  trace_injective := source_primitive_trace_injective B
  interior_or_boundary := source_primitive_interior_or_boundary B R h

end WP.V5.Stage1.BorderedClassics
