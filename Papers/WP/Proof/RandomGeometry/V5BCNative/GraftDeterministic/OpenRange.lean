import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Projection
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.SideNeighborhood
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.Sides

/-! Every actual quotient point represented by a graft triangle has a
neighborhood covered by its original triangle and side pairs. -/
noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot CanonicalGraftAtlas GraftRealizationProposal DecorationPath
open RootForestEdges RootForestGeometry WP.V5.Brownian.BC.Geometry OpeningHead
open GraftAtlasUnique SideDevelopment WP.V5.Local WP.V5.Local.Representation

private theorem orbit_fold_chart_apply (g : GraftedData) (v : GraftVertex g)
    (hV : graftLeaf g v) (s : Bool) (z : ℍ) :
    projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart v • z) =
      projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart v •
        ((if s then leafTranslation else leafTranslation⁻¹) • z)) := by
  let Γ := canonicalGraftGroup g
  let A := (canonicalGraftAtlas g).chart v
  let a : Deck Γ := ⟨graftFoldGenerator (canonicalGraftAtlas g) v,Subgroup.subset_closure ⟨v,hV,rfl⟩⟩
  let d : Deck Γ := if s then a else a⁻¹
  have he : (d : PSL2) = A * (if s then leafTranslation else leafTranslation⁻¹) * A⁻¹ := by
    cases s
    · change (A * leafTranslation * A⁻¹)⁻¹ = A * leafTranslation⁻¹ * A⁻¹
      group
    · rfl
  have hAct : d • (A • z) = A • ((if s then leafTranslation else leafTranslation⁻¹) • z) := by
    change ((d : PSL2) • (A • z)) = _
    rw [he,mul_smul,inv_smul_smul,mul_smul]
  change projection Γ (A • z) =
    projection Γ (A • ((if s then leafTranslation else leafTranslation⁻¹) • z))
  rw [←hAct,projection_smul]

private theorem piece_lift_distance (g : GraftedData) (G : GraftMetricRegularity g)
    (v w : GraftVertex g) (q t : Triangle) (A : PSL2)
    (hCenter : A • t.val = q.val) (hGlue : graftPiece g G w t = graftPiece g G v q)
    (hProj : ∀ z : ℍ, projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart w • z) =
      projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart v • (A • z)))
    (z : Triangle) :
    ∃ x : GraftedSurface g G,
      graftOrbitMap g G x =
        projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart v • (A • z.val)) ∧
      dist x (graftPiece g G v q) ≤ dist (A • z.val) q.val := by
  refine ⟨graftPiece g G w z,(graftOrbitMap_piece g G w z).trans (hProj z.val),?_⟩
  rw [←hGlue,←hCenter,(isometry_smul ℍ A).dist_eq]
  exact piece_dist_le g G w z t

private theorem paired_pieceMap_side_eq (g : GraftedData) (G : GraftMetricRegularity g)
    (v w : GraftVertex g) (j k : Fin 3) (t : ℝ) (h : graftPaired g v j w k) :
    graftPiece g G w (triangleSide k (graftCentre g v j + graftCentre g w k - t)) =
      graftPiece g G v (triangleSide j t) := by
  symm
  apply projection_eq_of_glue g G
  exact graft_tree_glue_actual g _ _ ⟨v,w,j,k,t,h,rfl,rfl⟩

private theorem folded_pieceMap_side_eq (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) (hV : graftLeaf g v) (t : ℝ) :
    graftPiece g G v (triangleSide 1 t) = graftPiece g G v (triangleSide 2 (-t)) := by
  apply projection_eq_of_glue g G
  exact Or.inl (graft_fold_glue_actual g _ _ ⟨v,t,hV,rfl,rfl⟩)

private theorem lift_same_piece (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) (q : Triangle) {z : ℍ} (hz : z ∈ triangleRegion) :
    ∃ x : GraftedSurface g G,
      graftOrbitMap g G x = projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart v • z) ∧
      dist x (graftPiece g G v q) ≤ dist z q.val :=
  ⟨graftPiece g G v ⟨z,hz⟩,graftOrbitMap_piece g G v ⟨z,hz⟩,
    piece_dist_le g G v ⟨z,hz⟩ q⟩

private theorem side_orbit_lift_neighborhood (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) (j : Fin 3) (t : ℝ) :
    ∃ U : Set ℍ, IsOpen U ∧ sidePoint j t ∈ U ∧
      ∀ z ∈ U, ∃ x : GraftedSurface g G,
        graftOrbitMap g G x =
          projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart v • z) ∧
        dist x (graftPiece g G v (triangleSide j t)) ≤ dist z (sidePoint j t) := by
  let D := canonicalGraftAtlas g
  rcases graftSide_paired_or_fold g v j with ⟨w,k,hPair⟩ | ⟨hLeaf,hj⟩
  · let c := graftCentre g v j + graftCentre g w k
    let A := developingStep j k c
    obtain ⟨U,hU,ht,hSub⟩ := actual_developed_seam_neighborhood j k c t
    refine ⟨U,hU,ht,?_⟩
    intro z hz
    rcases hSub hz with hzT | ⟨u,hu,he⟩
    · exact lift_same_piece g G v (triangleSide j t) hzT
    · have hChart := graft_chart_step D v w j k hPair
      change D.chart w = D.chart v * A at hChart
      change A • u = z at he
      rw [←he]
      exact piece_lift_distance g G v w (triangleSide j t) (triangleSide k (c-t)) A
        (developingStep_smul j k c t) (paired_pieceMap_side_eq g G v w j k t hPair)
        (fun z => by
          change projection _ (D.chart w • z) = projection _ (D.chart v • (A • z))
          rw [hChart,mul_smul]) ⟨u,hu⟩
  · fin_cases j
    · exact (hj rfl).elim
    · obtain ⟨U,hU,ht,hSub⟩ := actual_developed_fold_neighborhood_right t
      refine ⟨U,hU,ht,?_⟩
      intro z hz
      rcases hSub hz with hzT | ⟨u,hu,he⟩
      · exact lift_same_piece g G v (triangleSide 1 t) hzT
      · rw [←he]
        exact piece_lift_distance g G v v (triangleSide 1 t) (triangleSide 2 (-t)) leafTranslation
          (leafTranslation_seam t) (folded_pieceMap_side_eq g G v hLeaf t).symm
          (orbit_fold_chart_apply g v hLeaf true) ⟨u,hu⟩
    · obtain ⟨U,hU,ht,hSub⟩ := actual_developed_fold_neighborhood_left t
      refine ⟨U,hU,ht,?_⟩
      intro z hz
      rcases hSub hz with hzT | ⟨u,hu,he⟩
      · exact lift_same_piece g G v (triangleSide 2 t) hzT
      · rw [←he]
        have hCenter : leafTranslation⁻¹ • sidePoint 1 (-t) = sidePoint 2 t := by
          rw [←leafTranslation_seam (-t),inv_smul_smul,neg_neg]
        have hGlue := folded_pieceMap_side_eq g G v hLeaf (-t)
        rw [neg_neg] at hGlue
        exact piece_lift_distance g G v v (triangleSide 2 t) (triangleSide 1 (-t)) leafTranslation⁻¹
          hCenter hGlue (orbit_fold_chart_apply g v hLeaf false) ⟨u,hu⟩

/-- The original closed triangles supply lifts for all points in a small
neighborhood, with the same upper bound on displacement from the center. -/
theorem graftOrbit_local_lifts (g : GraftedData) (G : GraftMetricRegularity g)
    (v : GraftVertex g) (q : Triangle) :
    ∃ U : Set ℍ, IsOpen U ∧ q.val ∈ U ∧
      ∀ z ∈ U, ∃ x : GraftedSurface g G,
        graftOrbitMap g G x =
          projection (canonicalGraftGroup g) ((canonicalGraftAtlas g).chart v • z) ∧
        dist x (graftPiece g G v q) ≤ dist z q.val := by
  rcases trianglePoint_interior_or_side q with hIn | ⟨j,t,hSide⟩
  · exact ⟨developedTriangleInterior,isOpen_developedTriangleInterior,hIn,
      fun _ hz => lift_same_piece g G v q (developedTriangleInterior_subset hz)⟩
  · have hq : triangleSide j t = q := Subtype.ext hSide
    rw [←hq]
    exact side_orbit_lift_neighborhood g G v j t

/-- The literal development is open for the original chain metric topology. -/
theorem isOpenMap_graftOrbitMap (g : GraftedData) (G : GraftMetricRegularity g) :
    IsOpenMap (graftOrbitMap g G) := by
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  intro S hS
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨⟨v,q⟩,rfl⟩ := SeparationQuotient.surjective_mk x
  change graftPiece g G v q ∈ S at hx
  change (graftOrbitMap g G '' S) ∈ 𝓝 (graftOrbitMap g G (graftPiece g G v q))
  rw [graftOrbitMap_piece]
  obtain ⟨r,hr,hBall⟩ := Metric.isOpen_iff.mp hS _ hx
  obtain ⟨U,hU,hq,hSub⟩ := graftOrbit_local_lifts g G v q
  let W := U ∩ Metric.ball q.val r
  let A := (canonicalGraftAtlas g).chart v
  let Q := projection (canonicalGraftGroup g)
  have hLift : IsOpen ((fun z : ℍ => A • z) '' W) :=
    (Homeomorph.smul A).isOpenMap _ (hU.inter Metric.isOpen_ball)
  have hImage : IsOpen (Q '' (fun z : ℍ => A • z) '' W) :=
    (isOpenQuotientMap_projection _).isOpenMap _ hLift
  have hCenter : q.val ∈ W := ⟨hq,Metric.mem_ball_self hr⟩
  apply Filter.mem_of_superset (hImage.mem_nhds
    (mem_image_of_mem _ (mem_image_of_mem _ hCenter)))
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨x,hx,hd⟩ := hSub z hz.1
  exact ⟨x,hBall (hd.trans_lt hz.2),hx⟩

/-- The original canonical development has open image in the actual orbit
quotient, since no finite point of an original triangle is a boundary vertex. -/
theorem isOpen_range_graftOrbitMap (g : GraftedData) (G : GraftMetricRegularity g) :
    IsOpen (range (graftOrbitMap g G)) := by
  rw [←Set.image_univ]
  exact isOpenMap_graftOrbitMap g G _ isOpen_univ

end WP.V5.Brownian.BC.GraftDeterministic
