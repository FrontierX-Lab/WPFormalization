import Papers.WP.Proof.Geometry.CompactConvexPolygonAngleArea
import Papers.WP.Proof.Geometry.ActualFiniteCornerAngleSum

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric InnerProductGeometry

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.CircularSectors
open WP.Geometry.EuclideanConvexFan WP.Geometry.CornerCones WP.Geometry.CenterFans
open WP.Geometry.ConeAnglePartitions

section Affine
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f)) (c : ℂ) (hc : c ∈ interior (affineRegion f))

include hcompact c hc in
lemma affine_neighbor_indices_distinct (i : Fin (affineVertices f).card) :
    (finRotate (affineVertices f).card).symm i ≠ i ∧
      (finRotate (affineVertices f).card).symm i ≠ finRotate (affineVertices f).card i := by
  let := Fintype.ofFinite ι
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  let prev := next.symm i
  have hn : next prev = i := next.apply_symm_apply i
  have hpi : prev ≠ i := by
    intro he
    have hh := orderedAffineVertex_adjacent_ne f hcompact c hc prev
    apply hh
    rw [hn, he]
  refine ⟨hpi, ?_⟩
  intro he
  change prev = next i at he
  have hedge : cyclicTrueFace f hcompact c hc prev = cyclicTrueFace f hcompact c hc i := by
    apply Subtype.ext
    rw [cyclicTrueFace_spec, cyclicTrueFace_spec]
    change segment ℝ (p prev) (p (next prev)) = segment ℝ (p i) (p (next i))
    rw [hn, he]
    exact segment_symm ℝ _ _
  exact hpi (cyclicTrueFace_injective f hcompact c hc hedge)

include hcompact in
lemma affine_corner_cross_pos (i : Fin (affineVertices f).card) :
    0 < cross
      (orderedAffineVertex f c hc (finRotate (affineVertices f).card i) -
      orderedAffineVertex f c hc i)
      (orderedAffineVertex f c hc ((finRotate (affineVertices f).card).symm i) -
        orderedAffineVertex f c hc i) := by
  have hd := affine_neighbor_indices_distinct f hcompact c hc i
  exact orderedAffineVertex_strictConvexCycle f hcompact c hc i _ hd.1 hd.2

/-- The two original neighboring extreme vertices, with positive orientation. -/
def affineVertexCone (i : Fin (affineVertices f).card) : Set ℂ :=
  {x | x - orderedAffineVertex f c hc i ∈ positiveCone
    (orderedAffineVertex f c hc (finRotate (affineVertices f).card i) -
      orderedAffineVertex f c hc i)
    (orderedAffineVertex f c hc ((finRotate (affineVertices f).card).symm i) -
      orderedAffineVertex f c hc i)}

include hcompact in
lemma affineRegion_subset_vertexCone (i : Fin (affineVertices f).card) :
    affineRegion f ⊆ affineVertexCone f c hc i := by
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  let prev := next.symm i
  have hp := orderedAffineVertex_strictConvexCycle f hcompact c hc
  have hn : next prev = i := next.apply_symm_apply i
  intro x hx
  have hxHull : x ∈ convexHull ℝ (range p) := by
    rw [orderedAffineVertex_range, convexHull_affineVertices f hcompact]
    exact hx
  have hleft := hull_edge_nonneg hp i hxHull
  have hright := hull_edge_nonneg hp prev hxHull
  change 0 ≤ orient (p prev) (p (next prev)) x at hright
  rw [hn, orient_cyclic (p prev) (p i) x] at hright
  exact mem_positiveCone_of_cross_nonneg _ _ _ (affine_corner_cross_pos f hcompact c hc i)
    hleft hright

include hcompact in
/-- Finite affine inequalities give the actual polygon corner germ; no local cone input. -/
theorem exists_affine_corner_radius (i : Fin (affineVertices f).card) :
    ∃ r : ℝ, 0 < r ∧ affineRegion f ∩ ball (orderedAffineVertex f c hc i) r =
      affineVertexCone f c hc i ∩ ball (orderedAffineVertex f c hc i) r := by
  let p := orderedAffineVertex f c hc
  let next := finRotate (affineVertices f).card
  let prev := next.symm i
  obtain ⟨r, hr, hlocal⟩ := exists_triangle_cone_radius (p i) (p (next i)) (p prev)
    (affine_corner_cross_pos f hcompact c hc i).ne'
  have htri : centerTriangle (p i) (p (next i)) (p prev) ⊆ affineRegion f := by
    apply convexHull_min ?_ (convex_affineRegion f)
    intro x hx
    rcases hx with rfl | rfl | rfl
    all_goals exact (orderedAffineVertex_extreme f c hc _).1
  refine ⟨r, hr, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    exact ⟨affineRegion_subset_vertexCone f hcompact c hc i hx, hb⟩
  · rintro ⟨hx, hb⟩
    exact ⟨htri ((hlocal x hb).mp hx), hb⟩
end Affine

section Actual
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (o : ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hcompact : IsCompact (affineRegion f))
variable (hmodel : klein '' fundamentalDomain Γ C o = affineRegion f)
variable (hcenter : klein o ∈ interior (affineRegion f))

include hInv in
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
lemma restrictedTile_eq (γ : Γ) :
    γ • fundamentalDomain Γ C o = C ∩ dirichletTile Γ o γ := by
  ext z
  rw [mem_smul_set_iff_inv_smul_mem]
  change ((γ⁻¹ • z) ∈ dirichletCell Γ o ∧ (γ⁻¹ • z) ∈ C) ↔
    z ∈ C ∧ z ∈ γ • dirichletCell Γ o
  rw [mem_smul_set_iff_inv_smul_mem]
  constructor
  · rintro ⟨hzD, hzC⟩
    exact ⟨by simpa only [smul_inv_smul] using hInv γ (γ⁻¹ • z) hzC, hzD⟩
  · rintro ⟨hzC, hzD⟩
    exact ⟨hzD, hInv γ⁻¹ z hzC⟩

include hInv in
/-- The full actual finite tile star restricted to the same invariant original C. -/
theorem exists_restricted_tile_star (z : C) :
    ∃ r : ℝ, 0 < r ∧
      C ∩ ball z.val r = ⋃ γ : incidentTiles Γ o z.val,
        ball z.val r ∩ ((γ : Γ) • fundamentalDomain Γ C o) ∧
      Pairwise (fun γ δ : incidentTiles Γ o z.val =>
        Disjoint (interior ((γ : Γ) • fundamentalDomain Γ C o))
          (interior ((δ : Γ) • fundamentalDomain Γ C o))) := by
  obtain ⟨r, hr, hstar⟩ := exists_incident_tile_radius Γ o z.val
  refine ⟨r, hr, ?_, ?_⟩
  · ext w
    constructor
    · rintro ⟨hwC, hwB⟩
      obtain ⟨γ, hγ⟩ := exists_mem_translate_dirichletCell Γ o w
      exact mem_iUnion.mpr ⟨⟨γ, (hstar γ).mp ⟨w, hwB, hγ⟩⟩,
        hwB, by rw [restrictedTile_eq Γ C o hInv]; exact ⟨hwC, hγ⟩⟩
    · intro hw
      obtain ⟨γ, hb, ht⟩ := mem_iUnion.mp hw
      exact ⟨(restrictedTile_eq Γ C o hInv γ ▸ ht).1, hb⟩
  · intro γ δ hne
    apply (interiors_dirichletTiles_disjoint Γ o (fun he => hne (Subtype.ext he))).mono
    all_goals
      apply interior_mono
      rw [restrictedTile_eq Γ C o hInv]
      exact inter_subset_right

include hInv hc hcompact hmodel in
/-- The same actual incidence has one genuine inverse vertex, even on the physical boundary. -/
lemma incident_inverse_is_true_vertex (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    ∃ w : fundamentalDomain Γ C o, w.val = (γ : Γ)⁻¹ • z.val ∧
      klein w ∈ (affineRegion f).extremePoints ℝ := by
  have hwD : (γ : Γ)⁻¹ • z.val ∈ dirichletCell Γ o :=
    mem_smul_set_iff_inv_smul_mem.mp ((mem_incidentTiles Γ o z.val γ).mp γ.property)
  let w : fundamentalDomain Γ C o := ⟨(γ : Γ)⁻¹ • z.val, hwD, hInv _ _ z.property.2⟩
  have he : fundamentalProjection Γ C o z = fundamentalProjection Γ C o w := by
    apply Subtype.ext
    exact (OrbitSurface.projection_smul Γ (γ : Γ)⁻¹ z.val).symm
  exact ⟨w, rfl, (true_vertices_fiber_invariant Γ C o hInv hc f hcompact hmodel z w he).mp hz⟩

include hInv hc hcompact hmodel in
lemma exists_unique_restricted_incident_index (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    ∃! i : Fin (affineVertices f).card,
      klein ((γ : Γ)⁻¹ • z.val) = orderedAffineVertex f (klein o) hcenter i := by
  obtain ⟨w, hw, he⟩ := incident_inverse_is_true_vertex Γ C o hInv hc f hcompact hmodel z hz γ
  have hr : klein w ∈ range (orderedAffineVertex f (klein o) hcenter) := by
    rw [orderedAffineVertex_range, coe_affineVertices]
    exact he
  obtain ⟨i, hi⟩ := hr
  refine ⟨i, hw ▸ hi.symm, ?_⟩
  intro j hj
  exact orderedAffineVertex_injective f (klein o) hcenter (hj.symm.trans (hw ▸ hi.symm))

/-- Chosen only from the actual inverse-action vertex equality proved above. -/
def restrictedIncidentIndex (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    Fin (affineVertices f).card :=
  (exists_unique_restricted_incident_index Γ C o hInv hc f hcompact hmodel hcenter z hz γ).choose

lemma restrictedIncidentIndex_spec (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    klein ((γ : Γ)⁻¹ • z.val) = orderedAffineVertex f (klein o) hcenter
      (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ) :=
  (exists_unique_restricted_incident_index Γ C o hInv hc f hcompact hmodel hcenter z hz γ)
    |>.choose_spec.1

lemma restrictedIncidentIndex_injective (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    Function.Injective (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz) := by
  intro γ δ he
  have hh := (restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ).trans
    ((congrArg (orderedAffineVertex f (klein o) hcenter) he).trans
      (restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz δ).symm)
  exact Subtype.ext (inv_injective
    (IsCancelSMul.right_cancel (γ : Γ)⁻¹ (δ : Γ)⁻¹ z.val (klein_injective hh)))

/-- Actual common-chart rays use the transported original adjacent extreme vertices. -/
def restrictedIncidentRays (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) : ℂ × ℂ :=
  let j := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  (kleinAction g (p (finRotate (affineVertices f).card j)) - klein z,
    kleinAction g (p ((finRotate (affineVertices f).card).symm j)) - klein z)

lemma restricted_incident_pullback_cone_iff (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val)
    (x : ℂ) (hx : ‖x‖ ≤ 1) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))⁻¹ x ∈
      affineVertexCone f (klein o) hcenter
        (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ) ↔
      x - klein z ∈ positiveCone
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2 := by
  let j := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  have hvertex : klein ((γ : Γ)⁻¹ • z.val) = p j :=
    restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  have hn (k : Fin (affineVertices f).card) : ‖p k‖ ≤ 1 := by
    have hm := (orderedAffineVertex_extreme f (klein o) hcenter k).1
    rw [← hmodel] at hm
    obtain ⟨w, _, he⟩ := hm
    simpa only [he] using (klein_norm_lt_one w).le
  have hbase : kleinAction g (p j) = klein z := by
    rw [← hvertex, kleinAction_klein]
    exact congrArg klein (smul_inv_smul (γ : Γ) z.val)
  have hi : kleinAction g (kleinAction g⁻¹ x) = x := by
    simpa only [inv_inv] using kleinAction_inv_closedDisk g⁻¹ (by simpa using hx)
  have he := kleinAction_cone_iff g (p j)
    (p (finRotate (affineVertices f).card j))
    (p ((finRotate (affineVertices f).card).symm j)) (kleinAction g⁻¹ x)
    (hvertex ▸ klein_norm_lt_one _) (hn _) (hn _)
    (by simpa using kleinAction_maps_closedDisk g⁻¹ (by simpa using hx))
  rw [hi, hbase] at he
  exact he.symm

/-- True finite corner germs on the original inverse tiles of the SAME compact K. -/
lemma exists_restricted_incident_corner_radius (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w ∈ ball z.val r,
      w ∈ (γ : Γ) • fundamentalDomain Γ C o ↔
        klein ((γ : Γ)⁻¹ • w) ∈ affineVertexCone f (klein o) hcenter
          (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ) := by
  let j := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  obtain ⟨a, ha, hlocal⟩ := exists_affine_corner_radius f hcompact (klein o) hcenter j
  let g : ℍ → ℂ := fun w => klein ((γ : Γ)⁻¹ • w)
  have hg : Continuous g := continuous_klein.comp
    ((OrbitSurface.isometry_action Γ (γ : Γ)⁻¹).continuous)
  have hzU : z.val ∈ g ⁻¹' ball (orderedAffineVertex f (klein o) hcenter j) a := by
    change klein ((γ : Γ)⁻¹ • z.val) ∈
      ball (orderedAffineVertex f (klein o) hcenter j) a
    rw [restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ]
    exact mem_ball_self ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.preimage hg).mem_nhds hzU)
  refine ⟨r, hr, ?_⟩
  intro w hw
  have hb : g w ∈ ball (orderedAffineVertex f (klein o) hcenter j) a := hball hw
  rw [mem_smul_set_iff_inv_smul_mem]
  have hm : (γ : Γ)⁻¹ • w ∈ fundamentalDomain Γ C o ↔ g w ∈ affineRegion f := by
    rw [← hmodel]
    exact klein_injective.mem_set_image.symm
  rw [hm]
  constructor
  · intro h
    have hm : g w ∈ affineRegion f ∩ ball (orderedAffineVertex f (klein o) hcenter j) a :=
      ⟨h, hb⟩
    rw [hlocal] at hm
    exact hm.1
  · intro h
    have hm : g w ∈ affineVertexCone f (klein o) hcenter j ∩
        ball (orderedAffineVertex f (klein o) hcenter j) a := ⟨h, hb⟩
    rw [← hlocal] at hm
    exact hm.1

/-- Exact C-specific cone star in the one original Klein chart, with a genuine radius.
Coverage is of C, not of the ambient full disk at a physical boundary point. -/
theorem exists_restricted_incident_common_chart_radius (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ball (klein z) ε ⊆ ball (0 : ℂ) 1 ∧
      (∀ γ : incidentTiles Γ o z.val, ∀ x ∈ ball (klein z) ε,
        x ∈ klein '' ((γ : Γ) • fundamentalDomain Γ C o) ↔
          x - klein z ∈ positiveCone
            (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
            (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) ∧
      klein '' C ∩ ball (klein z) ε = ⋃ γ : incidentTiles Γ o z.val,
        ball (klein z) ε ∩ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
  let radius := fun γ : incidentTiles Γ o z.val =>
    (exists_restricted_incident_corner_radius Γ C o hInv hc f hcompact hmodel hcenter z hz γ).choose
  have hpos (γ : incidentTiles Γ o z.val) : 0 < radius γ :=
    (exists_restricted_incident_corner_radius Γ C o hInv hc f hcompact hmodel hcenter z hz γ)
      |>.choose_spec.1
  obtain ⟨a, ha, hstar⟩ := exists_incident_tile_radius Γ o z.val
  let U : Set ℍ := ball z.val a ∩ ⋂ γ : incidentTiles Γ o z.val, ball z.val (radius γ)
  have hU : IsOpen U := isOpen_ball.inter (isOpen_iInter_of_finite fun _ => isOpen_ball)
  have hzU : z.val ∈ U := ⟨mem_ball_self ha, mem_iInter.mpr fun γ => mem_ball_self (hpos γ)⟩
  have hK : IsOpenMap klein :=
    isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp
    ((hK U hU).mem_nhds ⟨z.val, hzU, rfl⟩)
  have hdisk : ball (klein z) ε ⊆ ball (0 : ℂ) 1 := by
    rintro x hx
    obtain ⟨w, _, rfl⟩ := hsmall hx
    simpa only [mem_ball, dist_zero_right] using klein_norm_lt_one w
  refine ⟨ε, hε, hdisk, ?_, ?_⟩
  · intro γ x hx
    obtain ⟨w, hw, hwx⟩ := hsmall hx
    have himg : x ∈ klein '' ((γ : Γ) • fundamentalDomain Γ C o) ↔
        w ∈ (γ : Γ) • fundamentalDomain Γ C o := by
      constructor
      · rintro ⟨y, hy, he⟩
        exact klein_injective (he.trans hwx.symm) ▸ hy
      · intro hy
        exact ⟨w, hy, hwx⟩
    have haction : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ)))⁻¹ x =
        klein ((γ : Γ)⁻¹ • w) := by
      rw [← hwx, ← map_inv, kleinAction_klein]
      rfl
    have hlink := restricted_incident_pullback_cone_iff Γ C o hInv hc f hcompact hmodel hcenter
      z hz γ x (by simpa using (ball_subset_closedBall (hdisk hx)))
    rw [haction] at hlink
    exact himg.trans (((exists_restricted_incident_corner_radius Γ C o hInv hc f hcompact hmodel
      hcenter z hz γ).choose_spec.2 w (mem_iInter.mp hw.2 γ)).trans hlink)
  · ext x
    constructor
    · rintro ⟨⟨w, hwC, hwx⟩, hx⟩
      obtain ⟨v, hv, hvx⟩ := hsmall hx
      have hwv : w = v := klein_injective (hwx.trans hvx.symm)
      obtain ⟨γ, hγ⟩ := exists_mem_translate_dirichletCell Γ o w
      have hi : γ ∈ incidentTiles Γ o z.val :=
        (hstar γ).mp ⟨w, hwv ▸ hv.1, hγ⟩
      exact mem_iUnion.mpr ⟨⟨γ, hi⟩, hx, w,
        by rw [restrictedTile_eq Γ C o hInv]; exact ⟨hwC, hγ⟩, hwx⟩
    · intro hx
      obtain ⟨γ, hb, w, hw, hwx⟩ := mem_iUnion.mp hx
      exact ⟨⟨w, (restrictedTile_eq Γ C o hInv γ ▸ hw).1, hwx⟩, hb⟩

/-- The actual cones cover the full tangent plane at each genuine interior vertex. -/
theorem restrictedIncidentCones_cover_of_interior (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (hzi : z.val ∈ interior C) :
    (⋃ γ : incidentTiles Γ o z.val, positiveCone
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) = univ := by
  obtain ⟨ε, hε, _, hgerms, hcover⟩ :=
    exists_restricted_incident_common_chart_radius Γ C o hInv hc f hcompact hmodel hcenter z hz
  have hzI : klein z ∈ interior (klein '' C) := by
    change z.val ∈ klein ⁻¹' interior (klein '' C)
    rwa [preimage_interior_klein_image]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_ball.inter isOpen_interior).mem_nhds ⟨mem_ball_self hε, hzI⟩)
  ext v
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction (klein z) v δ hδ
    have hm : klein z + t • v ∈ ⋃ γ : incidentTiles Γ o z.val,
        ball (klein z) ε ∩ klein '' ((γ : Γ) • fundamentalDomain Γ C o) := by
      rw [← hcover]
      exact ⟨interior_subset (hball hx).2, (hball hx).1⟩
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hm
    have hs := (hgerms γ _ hγ.1).mp hγ.2
    rw [add_sub_cancel_left] at hs
    exact mem_iUnion.mpr ⟨γ, (positive_smul_mem_cone_iff _ _ v t ht).mp hs⟩

/-- Genuine interior disjointness comes from the original deck tiles, not a cone table. -/
theorem restrictedIncidentCones_interiors_disjoint (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) :
    Pairwise (fun γ δ : incidentTiles Γ o z.val =>
      Disjoint (interior (positiveCone
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2))
      (interior (positiveCone
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz δ).1
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz δ).2))) := by
  obtain ⟨ε, hε, hdisk, hgerms, _⟩ :=
    exists_restricted_incident_common_chart_radius Γ C o hInv hc f hcompact hmodel hcenter z hz
  let rays := restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz
  intro γ δ hne
  apply Set.disjoint_left.mpr
  intro v hγ hδ
  obtain ⟨t, ht, hx⟩ := exists_positive_scaled_direction (klein z) v ε hε
  let x := klein z + t • v
  have hxnorm : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hdisk hx
  let w : ℍ := ⟨inverseKlein x, inverseKlein_im_pos x hxnorm⟩
  have hw : klein w = x := klein_inverseKlein x hxnorm
  have hint (η : incidentTiles Γ o z.val)
      (hη : v ∈ interior (positiveCone (rays η).1 (rays η).2)) :
      w ∈ interior (dirichletTile Γ o (η : Γ)) := by
    let O : Set ℂ := ball (klein z) ε ∩ (fun y : ℂ => y - klein z) ⁻¹'
      interior (positiveCone (rays η).1 (rays η).2)
    have ho : IsOpen O := isOpen_ball.inter
      (isOpen_interior.preimage (continuous_id.sub continuous_const))
    have hsub : O ⊆ klein '' ((η : Γ) • fundamentalDomain Γ C o) :=
      fun y hy => (hgerms η y hy.1).mpr (interior_subset hy.2)
    have hpre : klein ⁻¹' O ⊆ dirichletTile Γ o (η : Γ) := by
      intro y hy
      obtain ⟨a, ha, he⟩ := hsub hy
      have hay : a = y := klein_injective he
      exact (restrictedTile_eq Γ C o hInv η ▸ (hay ▸ ha)).2
    have hopen : IsOpen (klein ⁻¹' O) := ho.preimage continuous_klein
    have hwO : w ∈ klein ⁻¹' O := by
      change klein w ∈ O
      rw [hw]
      refine ⟨hx, ?_⟩
      change x - klein z ∈ interior (positiveCone (rays η).1 (rays η).2)
      dsimp only [x]
      rw [add_sub_cancel_left]
      exact positive_smul_mem_cone_interior _ _ v t ht hη
    exact interior_maximal hpre hopen hwO
  exact Set.disjoint_left.mp
    (interiors_dirichletTiles_disjoint Γ o (fun he => hne (Subtype.ext he)))
    (hint γ hγ) (hint δ hδ)

lemma restrictedIncidentRays_cross_pos (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    0 < cross
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2 := by
  let j := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  let g := Matrix.SpecialLinearGroup.mapGL ℝ ((γ : Γ) : SL(2, ℝ))
  have hn (k : Fin (affineVertices f).card) : ‖p k‖ ≤ 1 := by
    have hm := (orderedAffineVertex_extreme f (klein o) hcenter k).1
    rw [← hmodel] at hm
    obtain ⟨w, _, he⟩ := hm
    simpa only [he] using (klein_norm_lt_one w).le
  have hvertex : klein ((γ : Γ)⁻¹ • z.val) = p j :=
    restrictedIncidentIndex_spec Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  have hbase : kleinAction g (p j) = klein z := by
    rw [← hvertex, kleinAction_klein]
    exact congrArg klein (smul_inv_smul (γ : Γ) z.val)
  have hdet : g.val.det = 1 := by simp [g]
  have h := (kleinAction_orient_sign_closed g (p j)
    (p (finRotate (affineVertices f).card j))
    (p ((finRotate (affineVertices f).card).symm j)) (hn _) (hn _) (hn _)).1.mpr
      (by simpa only [hdet, one_pow, one_mul, orient, p] using
        affine_corner_cross_pos f hcompact (klein o) hcenter j)
  rw [hbase] at h
  exact h

lemma restricted_incident_poincare_angle_eq_vertex (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (γ : incidentTiles Γ o z.val) :
    angle (closedKleinTangentMap z
      (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1)
      (closedKleinTangentMap z
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) =
      canonicalKleinAngle ((γ : Γ)⁻¹ • z.val)
        (orderedAffineVertex f (klein o) hcenter (finRotate (affineVertices f).card
          (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ)))
        (orderedAffineVertex f (klein o) hcenter ((finRotate (affineVertices f).card).symm
          (restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ))) := by
  let j := restrictedIncidentIndex Γ C o hInv hc f hcompact hmodel hcenter z hz γ
  let p := orderedAffineVertex f (klein o) hcenter
  have hn (k : Fin (affineVertices f).card) : ‖p k‖ ≤ 1 := by
    have hm := (orderedAffineVertex_extreme f (klein o) hcenter k).1
    rw [← hmodel] at hm
    obtain ⟨w, _, he⟩ := hm
    simpa only [he] using (klein_norm_lt_one w).le
  have h := canonicalKleinAngle_smul (((γ : Γ) : SL(2, ℝ))) ((γ : Γ)⁻¹ • z.val)
    (p (finRotate (affineVertices f).card j))
    (p ((finRotate (affineVertices f).card).symm j)) (hn _) (hn _)
  have hcancel : ((γ : Γ) : SL(2, ℝ)) • ((γ : Γ)⁻¹ • z.val) = z.val :=
    smul_inv_smul (γ : Γ) z.val
  rw [hcancel, canonicalKleinAngle_eq] at h
  exact h

/-- The actual original inverse-vertex Poincare angles around an interior fiber sum to2π. -/
theorem sum_restricted_incident_angles_of_interior (z : fundamentalDomain Γ C o)
    (hz : klein z ∈ (affineRegion f).extremePoints ℝ) (hzi : z.val ∈ interior C) :
    ∑ γ : incidentTiles Γ o z.val,
      angle (closedKleinTangentMap z
        (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).1)
        (closedKleinTangentMap z
          (restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz γ).2) =
      2 * Real.pi := by
  let rays := restrictedIncidentRays Γ C o hInv hc f hcompact hmodel hcenter z hz
  let e := closedKleinTangentEquiv z.val
  have hfull := linearEquiv_cones_cover e (fun γ => (rays γ).1) (fun γ => (rays γ).2)
    (restrictedIncidentCones_cover_of_interior Γ C o hInv hc f hcompact hmodel hcenter z hz hzi)
  have hdisj := linearEquiv_cones_interiors_disjoint e
    (fun γ => (rays γ).1) (fun γ => (rays γ).2)
    (restrictedIncidentCones_interiors_disjoint Γ C o hInv hc f hcompact hmodel hcenter z hz)
  exact finite_cone_angles_sum_two_pi (fun γ => e (rays γ).1) (fun γ => e (rays γ).2)
    (fun γ => closedKleinTangentMap_cross_pos z.val _ _
      (restrictedIncidentRays_cross_pos Γ C o hInv hc f hcompact hmodel hcenter z hz γ))
    hfull hdisj

end Actual
end WP.Geometry.HyperbolicModel.ConvexDomain
