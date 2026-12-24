import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawOriginKleinPlane
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.OrbitGlobalMetric
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTriangleNeighborhood

/-! Closed tiles in the open Klein disk for the actual graft atlas and
its genuine canonical holonomy. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Brownian.BC.GraftDeterministic
open VertexRoot CanonicalGraftAtlas DecorationPath OpeningHead
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

abbrev GraftAtlasTileIndex (g : GraftedData) :=
  GraftVertex g × Deck (canonicalGraftGroup g)

def graftKleinChart (g : GraftedData) (a : GraftAtlasTileIndex g) : SL(2, ℝ) :=
  Classical.choose (QuotientGroup.mk_surjective ((a.2 : PSL2) * (canonicalGraftAtlas g).chart a.1))

theorem graftKleinChart_mk (g : GraftedData) (a : GraftAtlasTileIndex g) :
    (QuotientGroup.mk (graftKleinChart g a) : PSL2) =
      (a.2 : PSL2) * (canonicalGraftAtlas g).chart a.1 :=
  Classical.choose_spec (QuotientGroup.mk_surjective _)

def graftKleinAtlasTile (g : GraftedData) (a : GraftAtlasTileIndex g) : Set ℂ :=
  ball (0 : ℂ) 1 ∩ convexHull ℝ (range (graftKleinCorner (graftKleinChart g a)))

private theorem klein_range_ball : range klein = ball (0 : ℂ) 1 := by
  ext q
  constructor
  · rintro ⟨z,rfl⟩
    simpa only [mem_ball,dist_zero_right] using klein_norm_lt_one z
  · intro h
    exact ⟨kleinHomeomorph.symm ⟨q,h⟩,
      congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨q,h⟩)⟩

theorem graftKleinAtlasTile_eq_image (g : GraftedData) (a : GraftAtlasTileIndex g) :
    graftKleinAtlasTile g a = klein '' ((fun z : ℍ =>
      (a.2 : PSL2) • ((canonicalGraftAtlas g).chart a.1 • z)) '' triangleRegion) := by
  let B := graftKleinChart g a
  have he (z : ℍ) : B • z = (a.2 : PSL2) • ((canonicalGraftAtlas g).chart a.1 • z) := by
    rw [←mk_smul,graftKleinChart_mk,mul_smul]
  change _ = klein '' ((fun z => _) '' triangleRegion)
  simp only [←he]
  rw [sl_image_triangleRegion_eq_klein_preimage_hull,image_preimage_eq_inter_range,
    klein_range_ball,inter_comm]
  rfl

theorem graftKleinAtlasTile_cover (g : GraftedData) (G : GraftMetricRegularity g)
    (hS : Function.Surjective (graftOrbitMap g G)) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ∃ a : GraftAtlasTileIndex g, q ∈ graftKleinAtlasTile g a := by
  let z := kleinHomeomorph.symm ⟨q,hq⟩
  have hz : klein z = q := congrArg Subtype.val (kleinHomeomorph.apply_symm_apply ⟨q,hq⟩)
  obtain ⟨x,hx⟩ := hS (projection (canonicalGraftGroup g) z)
  let : PseudoMetricSpace (GraftRawPoint g) := graftPremetric g G
  obtain ⟨⟨v,w⟩,hw⟩ := SeparationQuotient.surjective_mk x
  have he : graftPiece g G v w = x := hw
  rw [←he,graftOrbitMap_piece] at hx
  obtain ⟨a,ha⟩ := (projection_eq_iff (canonicalGraftGroup g) _ _).mp hx
  refine ⟨(v,a),?_⟩
  rw [graftKleinAtlasTile_eq_image]
  exact ⟨z,⟨w.val,w.property,ha⟩,hz⟩

theorem graftKleinAtlasTile_cover_of_proper (g : GraftedData) (G : GraftMetricRegularity g)
    (hP : ProperSpace (GraftedSurface g G)) (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) :
    ∃ a : GraftAtlasTileIndex g, q ∈ graftKleinAtlasTile g a :=
  graftKleinAtlasTile_cover g G (graftOrbitMap_surjective_of_proper g G hP) q hq

private def graftKleinOpenTile (g : GraftedData) (a : GraftAtlasTileIndex g) : Set ℂ :=
  klein '' ((fun z : ℍ => (a.2 : PSL2) • z) '' graftTriangleInterior g a.1)

private theorem isOpen_graftKleinOpenTile (g : GraftedData) (a : GraftAtlasTileIndex g) :
    IsOpen (graftKleinOpenTile g a) := by
  have hK : IsOpenMap klein := isOpen_ball.isOpenMap_subtype_val.comp kleinHomeomorph.isOpenMap
  exact hK _ ((Homeomorph.smul (a.2 : PSL2)).isOpenMap _ (isOpen_graftTriangleInterior g a.1))

private theorem graftKleinOpenTile_subset (g : GraftedData) (a : GraftAtlasTileIndex g) :
    graftKleinOpenTile g a ⊆ graftKleinAtlasTile g a := by
  rw [graftKleinAtlasTile_eq_image]
  rintro _ ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,⟨z,developedTriangleInterior_subset hz,rfl⟩,rfl⟩

private theorem graftKleinAtlasTile_subset_closure (g : GraftedData) (a : GraftAtlasTileIndex g) :
    graftKleinAtlasTile g a ⊆ closure (graftKleinOpenTile g a) := by
  rw [graftKleinAtlasTile_eq_image]
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  let F (w : ℍ) := klein ((a.2 : PSL2) • ((canonicalGraftAtlas g).chart a.1 • w))
  have hC : Continuous F := continuous_klein.comp
    ((Homeomorph.smul (a.2 : PSL2)).continuous.comp
      (Homeomorph.smul ((canonicalGraftAtlas g).chart a.1)).continuous)
  have hSub : F '' developedTriangleInterior ⊆ graftKleinOpenTile g a := by
    rintro _ ⟨w,hw,rfl⟩
    exact ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
  apply closure_mono hSub
  exact image_closure_subset_closure_image hC
    ⟨z,triangleRegion_subset_closure_developedInterior hz,rfl⟩

private theorem graftKleinOpenTiles_disjoint (g : GraftedData) :
    Pairwise fun a b : GraftAtlasTileIndex g =>
      Disjoint (graftKleinOpenTile g a) (graftKleinOpenTile g b) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ ⟨_,⟨y,hy,rfl⟩,he⟩
  have hEq : (b.2 : PSL2) • y = (a.2 : PSL2) • x := klein_injective he
  let γ : Deck (canonicalGraftGroup g) := b.2⁻¹*a.2
  have hγ : (γ : PSL2) • x = y := by
    change ((b.2 : PSL2)⁻¹*(a.2 : PSL2)) • x = _
    rw [mul_smul,←hEq,inv_smul_smul]
  have hOne : (γ : PSL2) = 1 := by
    by_contra hn
    obtain ⟨u,s,hs⟩ := graftHolonomy_smul_tile_mem_exterior g _ γ.property hn a.1 hx
    rw [hγ] at hs
    exact disjoint_left.mp (graftFoldExterior_avoids_triangle g u b.1 s) hs hy
  have hSame : a.2 = b.2 := by
    have hEq : (b.2 : PSL2)⁻¹*(a.2 : PSL2) = 1 := hOne
    apply Subtype.ext
    calc
      (a.2 : PSL2) = (b.2 : PSL2) * ((b.2 : PSL2)⁻¹ * (a.2 : PSL2)) := by group
      _ = (b.2 : PSL2) := by rw [hEq,mul_one]
  rw [hOne,one_smul] at hγ
  have hv : a.1 = b.1 := by
    by_contra hV
    exact disjoint_left.mp (pairwise_graftTriangleInterior g hV) hx (hγ.symm ▸ hy)
  exact hab (Prod.ext hv hSame)

/-- The actual lifted tile interiors are disjoint, including distinct
deck translates of a single original triangle. -/
theorem graftKleinAtlasTiles_interiors_disjoint (g : GraftedData) :
    Pairwise fun a b : GraftAtlasTileIndex g =>
      Disjoint (interior (graftKleinAtlasTile g a)) (interior (graftKleinAtlasTile g b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro q ha hb
  have hCl := graftKleinAtlasTile_subset_closure g a (interior_subset ha)
  obtain ⟨y,hy,hyA⟩ := _root_.mem_closure_iff.mp hCl _ isOpen_interior hb
  have hCl' := graftKleinAtlasTile_subset_closure g b (interior_subset hy)
  obtain ⟨w,hwA,hwB⟩ := _root_.mem_closure_iff.mp hCl' _ (isOpen_graftKleinOpenTile g a) hyA
  exact disjoint_left.mp (graftKleinOpenTiles_disjoint g hab) hwA hwB

theorem graftKleinAtlasTile_interior_nonempty (g : GraftedData) (a : GraftAtlasTileIndex g) :
    (interior (graftKleinAtlasTile g a)).Nonempty := by
  let z : ℍ := ⟨⟨1/2,1⟩,by norm_num⟩
  have hz : z ∈ developedTriangleInterior := by
    rw [mem_developedTriangleInterior]
    change (0 : ℝ) < 1/2 ∧ (1:ℝ)/2 < 1 ∧ (1:ℝ)/2 < ((1:ℝ)/2)^2+1^2
    norm_num
  have hMem : klein ((a.2 : PSL2) • ((canonicalGraftAtlas g).chart a.1 • z)) ∈
      graftKleinOpenTile g a := ⟨_,⟨_,⟨z,hz,rfl⟩,rfl⟩,rfl⟩
  exact ⟨_,interior_maximal (graftKleinOpenTile_subset g a) (isOpen_graftKleinOpenTile g a) hMem⟩

theorem graftKleinCorner_mem_closure_atlasTile (g : GraftedData) (a : GraftAtlasTileIndex g)
    (i : Fin 3) : graftKleinCorner (graftKleinChart g a) i ∈ closure (graftKleinAtlasTile g a) := by
  let G := graftKleinCorner (graftKleinChart g a)
  let H := convexHull ℝ (range G)
  have hHull : H ⊆ closedBall (0 : ℂ) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro q ⟨j,rfl⟩
    exact kleinAction_maps_closedDisk _ (by
      simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le)
  have hIn : interior H ⊆ graftKleinAtlasTile g a := by
    intro q hq
    have hBall := interior_mono hHull hq
    rw [interior_closedBall] at hBall
    · exact ⟨hBall,interior_subset hq⟩
    · norm_num
  have hSub : graftKleinAtlasTile g a ⊆ H := inter_subset_right
  have hNonempty := (graftKleinAtlasTile_interior_nonempty g a).mono (interior_mono hSub)
  apply closure_mono hIn
  rw [(convex_convexHull ℝ (range G)).closure_interior_eq_closure_of_nonempty_interior hNonempty]
  exact subset_closure (subset_convexHull ℝ (range G) (mem_range_self i))

end WP.V5.Brownian.BC.GraftDeterministic
