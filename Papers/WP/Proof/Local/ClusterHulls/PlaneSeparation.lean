import Papers.WP.Proof.Local.ClusterHulls.HullTransport
import Papers.WP.Proof.Geometry.ActualFirstExteriorArc.Surgery
import Papers.WP.Proof.Geometry.NormalizedEdgeForms

/-! Halfspace separation for full geodesic lines in the actual Klein plane. -/

noncomputable section
set_option autoImplicit false
open Set Relation
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.ClusterHulls

open WP.External.ShortSupportingPieceGeometry
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.CyclicBoundary WP.Geometry.FiniteHalfspaces

theorem lineUnion_isPreconnected (A : LineFamily) (hA : IntersectionConnected A)
    (hLine : ∀ L ∈ A, IsLine L) : IsPreconnected (lineUnion A) :=
  IsPreconnected.biUnion_of_reflTransGen
    (fun L hL => by
      obtain ⟨a, ha, rfl⟩ := hLine L hL
      exact isPreconnected_range ha.continuous)
    (fun L hL K hK => by
      have hrel : (fun L K : Set ℍ => L ∈ A ∧ K ∈ A ∧ (L ∩ K).Nonempty) ≤
          (fun L K => (L ∩ K).Nonempty ∧ L ∈ A) :=
        fun _ _ h => ⟨h.2.2, h.1⟩
      exact ReflTransGen.mono hrel L K (hA L hL K hK))

/-- An actual whole line is exactly the zero locus of its nonconstant affine
supporting function in the original open Klein disk. -/
theorem exists_affine_of_isLine {L : Set ℍ} (hL : IsLine L) :
    ∃ f : ℂ →ᴬ[ℝ] ℝ, f.contLinear ≠ 0 ∧
      ∀ z : ℍ, f (klein z) = 0 ↔ z ∈ L := by
  obtain ⟨a, ha, rfl⟩ := hL
  obtain ⟨P, hP⟩ := WP.V5.Stage1.FirstExteriorArc.exists_frame_range a ha
  let f := boundaryAxisAffine P
  have he (z : ℍ) : f (klein z) = 0 ↔ z ∈ range (Axial.conjugateAxis P) :=
    boundaryAxisAffine_zero_iff P z
  refine ⟨f, ?_, fun z => (he z).trans (by rw [hP])⟩
  intro hz
  let v : ℍ := ⟨1 + Complex.I, by simp⟩
  let p := Axial.conjugateAxis P 0
  let q := P • v
  have hp : f (klein p) = 0 := (he p).mpr (mem_range_self 0)
  have hq : f (klein q) ≠ 0 := by
    intro h
    obtain ⟨t, ht⟩ := (he q).mp h
    have hv : Axial.axis t = v := (isometry_smul ℍ P).injective ht
    have hr := congrArg UpperHalfPlane.re hv
    simp [v, Axial.axis_re] at hr
  have h := f.contLinear_map_vsub (klein q) (klein p)
  rw [hz] at h
  change 0 = f (klein q) - f (klein p) at h
  exact hq (by linarith)

private theorem hull_subset_affine_nonpos {W : Set ℍ} (f : ℂ →ᴬ[ℝ] ℝ)
    (hf : ∀ z ∈ W, f (klein z) ≤ 0) :
    ∀ z ∈ closedGeodesicHull W, f (klein z) ≤ 0 := by
  let K : Set ℍ := {z | f (klein z) ≤ 0}
  have hc : IsClosed K := isClosed_le (f.continuous.comp continuous_klein) continuous_const
  let fs : Unit → ℂ →ᴬ[ℝ] ℝ := fun _ => f
  have hK : geodesicallyConvex K := by
    intro a ha s t hs ht r hr
    have hb : Wbtw ℝ s r t := mem_segment_iff_wbtw.mp (by simpa only [segment_eq_uIcc] using hr)
    have he : dist (a s) (a r) + dist (a r) (a t) = dist (a s) (a t) := by
      simpa only [ha.dist_eq] using dist_add_dist_eq_iff.mpr hb
    exact ((convex_affineRegion fs).segment_subset (fun _ => hs) (fun _ => ht)
      (metric_between_mem_klein_segment _ _ _ he)) ()
  intro z hz
  exact mem_sInter.mp hz K ⟨hc, hK, hf⟩

/-- Every genuine interior point of the original minimal closed hull lies
strictly inside any effective supporting halfspace containing the generators. -/
theorem affine_neg_of_hull_interior {W : Set ℍ} (f : ℂ →ᴬ[ℝ] ℝ)
    (hf : ∀ z ∈ W, f (klein z) ≤ 0) (hne : f.contLinear ≠ 0)
    {z : ℍ} (hz : z ∈ interior (closedGeodesicHull W)) :
    f (klein z) < 0 := by
  let H := closedGeodesicHull W
  have hzI : klein z ∈ interior (klein '' H) := by
    change z ∈ klein ⁻¹' interior (klein '' H)
    rw [preimage_interior_klein_image]
    exact hz
  have hle := hull_subset_affine_nonpos f hf z (interior_subset hz)
  refine lt_of_le_of_ne hle fun he => ?_
  have hfI (x : ℂ) (hx : x ∈ klein '' H) : f x ≤ 0 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact hull_subset_affine_nonpos f hf y hy
  exact (Set.disjoint_left.mp disjoint_interior_frontier hzI
    (supporting_zero_mem_frontier (klein '' H) f hne hfI (interior_subset hzI) he))

/-- The actual connected generators are on one strict side of every full line
disjoint from the union. -/
theorem source_strict_side {W : Set ℍ} (hW : IsPreconnected W) (f : ℂ →ᴬ[ℝ] ℝ)
    (hf : ∀ z ∈ W, f (klein z) ≠ 0) :
    (∀ z ∈ W, f (klein z) < 0) ∨ ∀ z ∈ W, 0 < f (klein z) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · exact Or.inl (by simp)
  have hcont : ContinuousOn (fun z : ℍ => f (klein z)) W := (f.continuous.comp continuous_klein).continuousOn
  rcases lt_or_gt_of_ne (hf p hp) with hp' | hp'
  · exact Or.inl fun z hz => ((same_strict_sign hW _ hcont hf p z hp hz).resolve_left
      (fun h => (not_lt_of_ge hp'.le) h.1)).2
  · exact Or.inr fun z hz => ((same_strict_sign hW _ hcont hf p z hp hz).resolve_right
      (fun h => (not_lt_of_ge hp'.le) h.1)).2

theorem line_disjoint_hull_interior (A : LineFamily) (hA : IntersectionConnected A)
    (hLine : ∀ L ∈ A, IsLine L) {L : Set ℍ} (hL : IsLine L)
    (hDis : Disjoint L (lineUnion A)) :
    Disjoint L (interior (closedGeodesicHull (lineUnion A))) := by
  obtain ⟨f, hf, hzero⟩ := exists_affine_of_isLine hL
  have havoid z (hz : z ∈ lineUnion A) : f (klein z) ≠ 0 := fun h =>
    Set.disjoint_left.mp hDis ((hzero z).mp h) hz
  apply Set.disjoint_left.mpr
  intro z hz hI
  rcases source_strict_side (lineUnion_isPreconnected A hA hLine) f havoid with hn | hp
  · have h := affine_neg_of_hull_interior f (fun y hy => (hn y hy).le) hf hI
    exact h.ne ((hzero z).mpr hz)
  · have hf' : (-f).contLinear ≠ 0 := by
      change -f.contLinear ≠ 0
      exact neg_ne_zero.mpr hf
    have h := affine_neg_of_hull_interior (-f) (fun y hy => (neg_neg_of_pos (hp y hy)).le) hf' hI
    exact h.ne (by change -f (klein z) = 0; rw [(hzero z).mpr hz, neg_zero])

end WP.V5.Local.ClusterHulls
