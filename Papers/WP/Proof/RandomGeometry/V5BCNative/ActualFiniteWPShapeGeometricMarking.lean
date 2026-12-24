import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeTileCompatibility
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPModelTileMap
import Papers.WP.Proof.Topology.PlaneIsotopyFromLocalIdentity

/-! Paste the literal finite model tiles to obtain the original oriented cofinite marking. -/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Brownian.BC.Geometry.ActualFiniteWPLocallyFiniteTileMap

variable {s : Shape} (x y : Coordinates s) (hx : StrictAdmissible 0 s x)
    (hy : StrictAdmissible 0 s y)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩)

local notation "T[" z "," hz "]" => (⟨(⟨s, z⟩ : FiniteTree),hz⟩ : StrictFiniteTree 0)
local notation "V[" z "]" => Vertex (.inl (⟨s, z⟩ : FiniteTree))
local notation "Addr[" z "," U "]" => V[z] × Deck (openingOldReference U).val
local notation "PutX" => actualFiniteWPTilePlacement T[x,hx] R
local notation "PutY" => actualFiniteWPTilePlacement T[y,hy] S
local notation "TileX" => actualFiniteWPClosedTile T[x,hx] R
local notation "TileY" => actualFiniteWPClosedTile T[y,hy] S
local notation "DeckMap" => actualFiniteCommonShapeDeckChange x y R S
local notation "VertexMap" => actualFiniteCommonShapeVertex x y
local notation "TileMap" => actualFiniteCommonShapeTileAddress x y R S

private def placedTriangle (t : StrictFiniteTree 0) (Q : FiniteRealization t.val)
    (a : Vertex (.inl t.val) × Deck (actualGroup Q.geometry.atlas Q.geometry.holonomy)) :
    Triangle ≃ₜ actualFiniteWPClosedTile t Q a :=
  (actualFiniteWPTilePlacement t Q a).subtype fun z =>
    ⟨fun h => ⟨z,h,rfl⟩, fun ⟨_w,hw,he⟩ => (actualFiniteWPTilePlacement t Q a).injective he ▸ hw⟩

private theorem tile_place_mul (t : StrictFiniteTree 0) (Q : FiniteRealization t.val)
    (v : Vertex (.inl t.val)) (d g : Deck (actualGroup Q.geometry.atlas Q.geometry.holonomy))
    (z : ℍ) :
    actualFiniteWPTilePlacement t Q (v,d*g) z =
      (d : PSL2) • actualFiniteWPTilePlacement t Q (v,g) z := by
  simp only [actual_finite_wp_tile_placement,Subgroup.coe_mul,mul_smul]

private theorem tile_place_root (t : StrictFiniteTree 0) (Q : FiniteRealization t.val) (z : ℍ) :
    actualFiniteWPTilePlacement t Q (rootVertex (.inl t.val),1) z = z := by
  rw [actual_finite_wp_tile_placement,Q.geometry.atlas.root_chart,
    Subgroup.coe_one,one_smul,one_smul]

private theorem inverse_side_coordinates (G : ∀ _v : V[x], Triangle ≃ₜ Triangle)
    (hG : ∀ v j r, G v (triangleSide j r) =
      triangleSide j (r + actualFiniteCommonShapeSideShift x y v j))
    (v : V[y]) (j : Fin 3) (r : ℝ) :
    (G ((VertexMap).symm v)).symm (triangleSide j r) =
      triangleSide j (r + actualFiniteCommonShapeSideShift y x v j) := by
  let w := (VertexMap).symm v
  have hw : VertexMap w = v := (VertexMap).apply_symm_apply v
  apply (G w).injective
  rw [(G w).apply_symm_apply,hG]
  have hD := actual_finite_common_shape_side_shift_reverse x y w j
  rw [hw] at hD
  rw [hD,add_assoc,neg_add_cancel,add_zero]

set_option maxHeartbeats 3500000 in
-- The ambient map, original chart subtypes and both locally finite covers are built together.
include hx hy in
/-- The same literal finite shape produces an oriented equivariant marking of
its actual free deck words for arbitrary strict parameters. -/
theorem actual_finite_common_shape_has_geometric_marking :
    HasGeometricMarking (openingOldReference R)
      (actualFiniteCommonShapeRepresentation x y R S) := by
  let d := actualFiniteCommonShapeSideShift x y
  let G (v : V[x]) := Classical.choose (exists_actual_finite_wp_model_tile_map (d v))
  have hG (v : V[x]) := Classical.choose_spec (exists_actual_finite_wp_model_tile_map (d v))
  have hInv (v : V[y]) (j : Fin 3) (r : ℝ) :
      (G ((VertexMap).symm v)).symm (triangleSide j r) =
        triangleSide j (r + actualFiniteCommonShapeSideShift y x v j) :=
    inverse_side_coordinates x y G (fun v => (hG v).1) v j r
  let X := placedTriangle T[x,hx] R
  let Y := placedTriangle T[y,hy] S
  let F (a : Addr[x,R]) : TileX a ≃ₜ TileY (TileMap a) :=
    (X a).symm.trans ((G a.1).trans (Y (TileMap a)))
  obtain ⟨hCoverX,hLocalX,hClosedX⟩ := actual_finite_wp_atlas_closed_cover T[x,hx] R
  obtain ⟨hCoverY,hLocalY,hClosedY⟩ := actual_finite_wp_atlas_closed_cover T[y,hy] S
  have hCoverY' (z : ℍ) : ∃ a : Addr[x,R], z ∈ TileY (TileMap a) := by
    obtain ⟨b,hb⟩ := hCoverY z
    obtain ⟨a,rfl⟩ := (TileMap).surjective b
    exact ⟨a,hb⟩
  have hLocalY' : LocallyFinite fun a : Addr[x,R] => TileY (TileMap a) :=
    hLocalY.comp_injective (TileMap).injective
  have hAgreeX (a b : Addr[x,R]) (z : ℍ) (ha : z ∈ TileX a) (hb : z ∈ TileX b) :
      (F a ⟨z,ha⟩).val = (F b ⟨z,hb⟩).val := by
    let q := (X a).symm ⟨z,ha⟩
    let u := (X b).symm ⟨z,hb⟩
    have hq : PutX a q.val = z := congrArg Subtype.val ((X a).apply_symm_apply ⟨z,ha⟩)
    have hu : PutX b u.val = z := congrArg Subtype.val ((X b).apply_symm_apply ⟨z,hb⟩)
    exact (actual_finite_common_shape_tiles_agree x y hx hy R S G (fun v => (hG v).1)
      a b q u (hu.trans hq.symm)).symm
  have hAgreeY (a b : Addr[x,R]) (z : ℍ) (ha : z ∈ TileY (TileMap a))
      (hb : z ∈ TileY (TileMap b)) :
      ((F a).symm ⟨z,ha⟩).val = ((F b).symm ⟨z,hb⟩).val := by
    let q := (Y (TileMap a)).symm ⟨z,ha⟩
    let u := (Y (TileMap b)).symm ⟨z,hb⟩
    have hq : PutY (TileMap a) q.val = z := congrArg Subtype.val
      ((Y (TileMap a)).apply_symm_apply ⟨z,ha⟩)
    have hu : PutY (TileMap b) u.val = z := congrArg Subtype.val
      ((Y (TileMap b)).apply_symm_apply ⟨z,hb⟩)
    have hC := (actual_finite_common_shape_tiles_agree y x hy hx S R
      (fun v => (G ((VertexMap).symm v)).symm) hInv (TileMap a) (TileMap b) q u
      (hu.trans hq.symm)).symm
    change PutX a ((G a.1).symm q).val = PutX b ((G b.1).symm u).val
    have hV (a : Addr[x,R]) : (VertexMap).symm (TileMap a).1 = a.1 :=
      (VertexMap).symm_apply_apply a.1
    rw [←actual_finite_common_shape_tile_address_symm x y R S,
      Equiv.symm_apply_apply,Equiv.symm_apply_apply,hV a,hV b] at hC
    exact hC
  obtain ⟨f,hF⟩ := exists_homeomorph_of_locally_finite_tile_maps TileX
    (fun a => TileY (TileMap a)) hCoverX hCoverY' hLocalX hLocalY' hClosedX
    (fun a => hClosedY (TileMap a)) F hAgreeX hAgreeY
  have hEval (a : Addr[x,R]) (q : Triangle) :
      f (PutX a q.val) = PutY (TileMap a) (G a.1 q).val := by
    have h := hF a (X a q)
    change f (PutX a q.val) = PutY (TileMap a) (G a.1 ((X a).symm (X a q))).val at h
    rwa [(X a).symm_apply_apply] at h
  refine ⟨f,?_,?_⟩
  · let v := rootVertex (.inl (⟨s, x⟩ : FiniteTree))
    let a : Addr[x,R] := (v,1)
    obtain ⟨p,hp,hNear⟩ := (hG v).2
    apply WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq f p
    have hZ : ∀ᶠ z in 𝓝 p, z ∈ triangleRegion := mem_interior_iff_mem_nhds.mp hp
    filter_upwards [hNear,hZ] with z hz hzi
    have hMap : TileMap a = (rootVertex (.inl (⟨s, y⟩ : FiniteTree)),1) := by
      apply Prod.ext
      · exact actual_finite_common_shape_vertex_root x y
      · change DeckMap 1 = 1
        exact map_one _
    have h := hEval a ⟨z,hzi⟩
    rw [hMap,tile_place_root,tile_place_root] at h
    exact h.trans (hz hzi)
  · intro b z
    obtain ⟨a,q,g,rfl⟩ := actual_finite_atlas_cover T[x,hx] R z
    rw [←actual_finite_wp_tile_placement T[x,hx] R (a,g) q.val]
    change f ((b : PSL2) • PutX (a,g) q.val) =
      (DeckMap b : PSL2) • f (PutX (a,g) q.val)
    rw [←tile_place_mul T[x,hx] R a b g q.val,hEval,hEval]
    have hMap : TileMap (a,b*g) = (VertexMap a,DeckMap b * DeckMap g) := by
      apply Prod.ext
      · rfl
      · change DeckMap (b * g) = DeckMap b * DeckMap g
        exact map_mul _ _ _
    rw [hMap,tile_place_mul]
    rfl

end WP.V5.Brownian.BC.FiniteForestGeometry
