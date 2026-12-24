import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPAtlasTileOverlap
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeTileIncidence

/-! The physical relative tile maps agree on both identified sides of every original seam. -/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot OpeningHead
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

variable {s : Shape} (x y : Coordinates s) (hx : StrictAdmissible 0 s x)
    (hy : StrictAdmissible 0 s y)
    (R : FiniteRealization ⟨s, x⟩) (S : FiniteRealization ⟨s, y⟩)

local notation "T[" z "," hz "]" => (⟨(⟨s, z⟩ : FiniteTree),hz⟩ : StrictFiniteTree 0)
local notation "V[" z "]" => Vertex (.inl (⟨s, z⟩ : FiniteTree))
local notation "Addr[" z "," U "]" => V[z] × Deck (openingOldReference U).val
local notation "PutX" => actualFiniteWPTilePlacement T[x,hx] R
local notation "PutY" => actualFiniteWPTilePlacement T[y,hy] S

/-- The equivalent literal rooted address and literal free deck word. -/
def actualFiniteCommonShapeTileAddress : Addr[x,R] ≃ Addr[y,S] :=
  (actualFiniteCommonShapeVertex x y).prodCongr
    (actualFiniteCommonShapeDeckChange x y R S).toEquiv

local notation "Map" => actualFiniteCommonShapeTileAddress x y R S

theorem actual_finite_common_shape_tile_address_symm :
    (Map).symm = actualFiniteCommonShapeTileAddress y x S R := rfl

private theorem map_fold_neighbor (a : Addr[x,R]) (v : OpeningFoldIndex ⟨s, x⟩)
    (positive : Bool) :
    Map (actualFiniteWPFoldNeighbor T[x,hx] R a v positive) =
      actualFiniteWPFoldNeighbor T[y,hy] S (Map a)
        (actualFiniteCommonShapeFold x y v) positive := by
  apply Prod.ext
  · rfl
  · let E := actualFiniteCommonShapeDeckChange x y R S
    have hg := actual_finite_common_shape_fold_deck x y R S v
    cases positive
    · change E (a.2 * (actualFiniteLeafDeck R.geometry.atlas R.geometry.holonomy v)⁻¹) =
        E a.2 * (actualFiniteLeafDeck S.geometry.atlas S.geometry.holonomy
          (actualFiniteCommonShapeFold x y v))⁻¹
      rw [map_mul,map_inv,hg]
    · change E (a.2 * actualFiniteLeafDeck R.geometry.atlas R.geometry.holonomy v) =
        E a.2 * actualFiniteLeafDeck S.geometry.atlas S.geometry.holonomy
          (actualFiniteCommonShapeFold x y v)
      rw [map_mul,hg]

set_option maxHeartbeats 1000000 in
-- The developed center and two deck addresses are compared in the physical chart.
/-- The same exact overlap equation persists when each triangle is moved by
its physical relative center shifts and every deck address uses the original words. -/
theorem actual_finite_common_shape_tiles_agree
    (F : ∀ _v : V[x], Triangle ≃ₜ Triangle)
    (hF : ∀ (v : V[x]) j r, F v (triangleSide j r) =
      triangleSide j (r + actualFiniteCommonShapeSideShift x y v j))
    (a b : Addr[x,R]) (q u : Triangle) (h : PutX b u.val = PutX a q.val) :
    PutY (Map b) (F b.1 u).val = PutY (Map a) (F a.1 q).val := by
  rcases actual_finite_wp_atlas_tile_overlap T[x,hx] R a b q u h with
    ⟨rfl,rfl⟩ | ⟨w,j,k,r,hPair,rfl,hq,hu⟩ | ⟨v,positive,r,hv,rfl,hq,hu⟩
  · rfl
  · let C := vertexCentre (.inl (⟨s, x⟩ : FiniteTree)) a.1 j +
      vertexCentre (.inl (⟨s, x⟩ : FiniteTree)) w k
    let C' := vertexCentre (.inl (⟨s, y⟩ : FiniteTree)) (Map a).1 j +
      vertexCentre (.inl (⟨s, y⟩ : FiniteTree)) (Map (w,a.2)).1 k
    have hQ : q = triangleSide j r := Subtype.ext hq
    have hU : u = triangleSide k (C-r) := Subtype.ext hu
    have hNew := (actual_finite_common_shape_paired x y a.1 w j k).mp hPair
    have eqPhase : C - r + actualFiniteCommonShapeSideShift x y w k =
        C' - (r + actualFiniteCommonShapeSideShift x y a.1 j) := by
      have hA : (Map a).1 = actualFiniteCommonShapeVertex x y a.1 := rfl
      have hW : (Map (w,a.2)).1 = actualFiniteCommonShapeVertex x y w := rfl
      dsimp only [C,C',actualFiniteCommonShapeSideShift]
      rw [hA,hW]
      ring
    rw [hQ,hU,hF,hF,eqPhase]
    exact (actual_finite_wp_paired_readout T[y,hy] S (Map a) (Map (w,a.2)).1
      j k hNew (r + actualFiniteCommonShapeSideShift x y a.1 j)).symm
  · let j : Fin 3 := if positive then 1 else 2
    let k : Fin 3 := if positive then 2 else 1
    let b := actualFiniteWPFoldNeighbor T[x,hx] R a v positive
    have hQ : q = triangleSide j r := Subtype.ext hq
    have hU : u = triangleSide k (-r) := Subtype.ext hu
    have hA (i : Fin 3) : actualFiniteCommonShapeSideShift x y a.1 i = 0 :=
      hv ▸ actual_finite_common_shape_side_shift_fold x y v i
    have hB : b.1 = a.1 := rfl
    have hV : (actualFiniteCommonShapeFold x y v).val = (Map a).1 := by
      rw [actual_finite_common_shape_fold_vertex,hv]
      rfl
    rw [hQ,hU,hF,hF,hA,hB,hA,add_zero,add_zero,map_fold_neighbor]
    exact (actual_finite_wp_fold_readout T[y,hy] S (Map a)
      (actualFiniteCommonShapeFold x y v) hV positive r).symm

end WP.V5.Brownian.BC.FiniteForestGeometry
