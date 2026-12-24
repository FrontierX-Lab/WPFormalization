import Papers.WP.Proof.Local.BallBorel.ShortTranslations

/-! Actual quotient covering maps and closed-ball lifts. The fixed Dirichlet
transversal specification supplies a shortest representative in each orbit;
no arbitrary section or ball reconstruction field is assumed. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements

/-- The actual natural covering map induced by inclusion of deck groups. -/
def subgroupProjection (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) :
    OrbitSurface H → OrbitSurface Gamma :=
  Quotient.lift (projection Gamma) (by
    intro z w hzw
    exact Quotient.sound (orbit_subset_of_group_le H Gamma hHG w hzw))

@[simp] theorem subgroupProjection_projection (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) (z : ℍ) :
    subgroupProjection H Gamma hHG (projection H z) = projection Gamma z := rfl

@[fun_prop] theorem continuous_subgroupProjection (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) :
    Continuous (subgroupProjection H Gamma hHG) := by
  apply (isOpenQuotientMap_projection H).continuous_comp_iff.mp
  exact continuous_projection Gamma

@[fun_prop] theorem measurable_subgroupProjection (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) :
    Measurable (subgroupProjection H Gamma hHG) :=
  (continuous_subgroupProjection H Gamma hHG).measurable

theorem orbitDistance_eq_cover_distance_on_dirichlet (Gamma : SurfaceGroup)
    (z : ℍ) (hz : z ∈ dirichletDomain Gamma) :
    orbitDistance Gamma UpperHalfPlane.I z = dist UpperHalfPlane.I z := by
  apply le_antisymm
  · exact orbitDistance_le_cover_distance Gamma _ _
  · apply (le_infDist ⟨z, MulAction.mem_orbit_self z⟩).mpr
    intro y hy
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    exact (hz a).elim le_of_lt (fun h => h.1.le)

/-- The original literal Dirichlet transversal gives a cover-ball lift of
every quotient closed-ball point. -/
theorem exists_cover_ball_lift (C : QuotientClassicalGeometry) (Gamma : SurfaceGroup)
    (r : ℝ) (x : OrbitSurface Gamma)
    (hx : quotientDistance Gamma (root Gamma) x ≤ r) :
    ∃ z : ℍ, projection Gamma z = x ∧ dist UpperHalfPlane.I z ≤ r := by
  rcases C.geometry Gamma with ⟨hs, ht, hi, ho, hm, hj, hc, ha⟩
  have hx' : x ∈ projection Gamma '' dirichletDomain Gamma := by
    rw [hc]
    trivial
  obtain ⟨z, hz, rfl⟩ := hx'
  refine ⟨z, rfl, ?_⟩
  change orbitDistance Gamma UpperHalfPlane.I z ≤ r at hx
  rwa [orbitDistance_eq_cover_distance_on_dirichlet Gamma z hz] at hx

/-- The natural covering map cannot increase the fixed quotient distance. -/
theorem subgroupProjection_distance_le (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) (x y : OrbitSurface H) :
    quotientDistance Gamma (subgroupProjection H Gamma hHG x)
      (subgroupProjection H Gamma hHG y) ≤ quotientDistance H x y := by
  obtain ⟨z, rfl⟩ := projection_surjective H x
  obtain ⟨w, rfl⟩ := projection_surjective H y
  exact infDist_le_infDist_of_subset (orbit_subset_of_group_le H Gamma hHG w)
    ⟨w, MulAction.mem_orbit_self w⟩

/-- Same short translations imply an isometry on the complete closed ball,
with its restricted ambient quotient metric. -/
theorem subgroupProjection_ball_distance (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group)
    (x y : OrbitSurface H) (hx : x ∈ ambientClosedBall H r)
    (hy : y ∈ ambientClosedBall H r) :
    quotientDistance Gamma (subgroupProjection H Gamma hHG x)
      (subgroupProjection H Gamma hHG y) = quotientDistance H x y := by
  obtain ⟨z, rfl, hz⟩ := exists_cover_ball_lift C H r x hx
  obtain ⟨w, rfl, hw⟩ := exists_cover_ball_lift C H r y hy
  exact (orbitDistance_eq_of_short_translations H Gamma hHG r hshort z w hz hw).symm

theorem subgroupProjection_ball_injective (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group) :
    Set.InjOn (subgroupProjection H Gamma hHG) (ambientClosedBall H r) := by
  intro x hx y hy hxy
  have hd := subgroupProjection_ball_distance C H Gamma hHG r hshort x y hx hy
  rw [hxy, quotientDistance_self] at hd
  exact (C.geometry H).2.2.1 x y |>.mp hd.symm

/-- Every ambient closed-ball point is hit by the natural map from the
smaller quotient closed ball. This only uses group inclusion, not agreement. -/
theorem subgroupProjection_ball_surjective (C : QuotientClassicalGeometry)
    (H Gamma : SurfaceGroup) (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ) :
    Set.SurjOn (subgroupProjection H Gamma hHG)
      (ambientClosedBall H r) (ambientClosedBall Gamma r) := by
  intro y hy
  obtain ⟨z, rfl, hz⟩ := exists_cover_ball_lift C Gamma r y hy
  exact ⟨projection H z, (orbitDistance_le_cover_distance H _ _).trans hz, rfl⟩

theorem subgroupProjection_ball_mapsTo (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ) :
    Set.MapsTo (subgroupProjection H Gamma hHG)
      (ambientClosedBall H r) (ambientClosedBall Gamma r) := by
  intro x hx
  exact (subgroupProjection_distance_le H Gamma hHG (root H) x).trans hx

end WP.V5.Local.BallBorel
