import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualAtlasCover
import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.SideNeighborhood
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteRootLeafLabels

/-! A deck collision of two chamber points is governed by the actual
two-tile neighborhood of the target point, including fold boundaries. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead GraftDeterministic SideDevelopment
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry

variable (t : StrictFiniteTree 0) (R : FiniteRealization t.val)

local notation "Γ" => actualGroup R.geometry.atlas R.geometry.holonomy
local notation "D" => R.geometry.atlas

/-- The union of the literal finite code's open developed tiles. -/
def bcFiniteDevelopedTileInteriors : Set ℍ :=
  ⋃ v : Vertex (.inl t.val), (fun z : ℍ => (D).chart v • z) '' interior triangleRegion

private theorem bc_finite_chamber_open :
    IsOpen (bcFiniteDevelopedTileInteriors t R) :=
  isOpen_iUnion fun v => (Homeomorph.smul ((D).chart v)).isOpenMap _ isOpen_interior

theorem actual_bc_finite_closed_tile_in_closure (v : Vertex (.inl t.val)) (z : ℍ)
    (hz : z ∈ triangleRegion) : (D).chart v • z ∈ closure (bcFiniteDevelopedTileInteriors t R) := by
  have hOpen : developedTriangleInterior ⊆ interior triangleRegion :=
    interior_maximal developedTriangleInterior_subset isOpen_developedTriangleInterior
  have hZ := (closure_mono hOpen) (triangleRegion_subset_closure_developedInterior hz)
  have hImg : (fun z : ℍ => (D).chart v • z) '' closure (interior triangleRegion) =
      closure ((fun z : ℍ => (D).chart v • z) '' interior triangleRegion) :=
    (Homeomorph.smul ((D).chart v)).image_closure (interior triangleRegion)
  have hC : (D).chart v • z ∈
      closure ((fun z : ℍ => (D).chart v • z) '' interior triangleRegion) := by
    rw [← hImg]
    exact ⟨z,hZ,rfl⟩
  exact closure_mono (subset_iUnion (fun w : Vertex (.inl t.val) =>
    (fun z : ℍ => (D).chart w • z) '' interior triangleRegion) v) hC

private theorem bc_finite_deck_chambers_disjoint {d e : Deck Γ} (hde : d ≠ e) :
    Disjoint ((fun z : ℍ => (d : PSL2) • z) '' bcFiniteDevelopedTileInteriors t R)
      ((fun z : ℍ => (e : PSL2) • z) '' bcFiniteDevelopedTileInteriors t R) := by
  apply disjoint_left.mpr
  rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,hEq⟩
  obtain ⟨v,x,hx,rfl⟩ := mem_iUnion.mp hp
  obtain ⟨w,y,hy,rfl⟩ := mem_iUnion.mp hq
  have hAddr : (v,d) ≠ (w,e) := fun h => hde (congrArg Prod.snd h)
  exact disjoint_left.mp (actual_finite_atlas_interiors_disjoint t R hAddr)
    ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩

private theorem bc_isOpen_deck_chamber (d : Deck Γ) :
    IsOpen ((fun z : ℍ => (d : PSL2) • z) '' bcFiniteDevelopedTileInteriors t R) :=
  (Homeomorph.smul (d : PSL2)).isOpenMap _ (bc_finite_chamber_open t R)

private theorem bc_deck_chamber_cover_forces_local_deck (x y : ℍ) (d : Deck Γ)
    (hxy : (d : PSL2) • x = y) (hx : x ∈ closure (bcFiniteDevelopedTileInteriors t R))
    (U : Set ℍ) (hU : IsOpen U) (hy : y ∈ U) (s : Set (Deck Γ))
    (hCover : U ⊆ ⋃ e ∈ s,
      (fun z : ℍ => (e : PSL2) • z) '' closure (bcFiniteDevelopedTileInteriors t R)) :
    d ∈ s := by
  let F := bcFiniteDevelopedTileInteriors t R
  let V (e : Deck Γ) := (fun z : ℍ => (e : PSL2) • z) '' F
  have hcl (e : Deck Γ) :
      (fun z : ℍ => (e : PSL2) • z) '' closure F = closure (V e) :=
    (Homeomorph.smul (e : PSL2)).image_closure F
  have hY : y ∈ closure (V d) := by
    rw [←hcl]
    exact ⟨x,hx,hxy⟩
  obtain ⟨z,hz,hV⟩ := mem_closure_iff_nhds.mp hY U (hU.mem_nhds hy)
  have hC := hCover hz
  obtain ⟨e,he,hE⟩ := mem_iUnion₂.mp hC
  have hZ : z ∈ closure (V e) := by rwa [←hcl]
  obtain ⟨_,hvd,hve⟩ := mem_closure_iff_nhds.mp hZ (V d)
    ((bc_isOpen_deck_chamber t R d).mem_nhds hV)
  by_contra hN
  have hne : d ≠ e := fun h => hN (h.symm ▸ he)
  exact disjoint_left.mp (bc_finite_deck_chambers_disjoint t R hne) hvd hve

private theorem bc_finite_chart_neighborhood_identity
    (v : Vertex (.inl t.val)) (U : Set ℍ) (hU : IsOpen U) (z : ℍ) (hz : z ∈ U)
    (hCl : ∀ w ∈ U, (D).chart v • w ∈ closure (bcFiniteDevelopedTileInteriors t R))
    (x : ℍ) (d : Deck Γ) (heq : (d : PSL2) • x = (D).chart v • z)
    (hx : x ∈ closure (bcFiniteDevelopedTileInteriors t R)) : d = 1 := by
  let V := (fun w : ℍ => (D).chart v • w) '' U
  have hV : IsOpen V := (Homeomorph.smul ((D).chart v)).isOpenMap _ hU
  have hZ : (D).chart v • z ∈ V := ⟨z,hz,rfl⟩
  have hCover : V ⊆ ⋃ e ∈ ({(1 : Deck Γ)} : Set (Deck Γ)),
      (fun u : ℍ => (e : PSL2) • u) '' closure (bcFiniteDevelopedTileInteriors t R) := by
    rintro _ ⟨w,hw,rfl⟩
    apply mem_iUnion₂.mpr
    exact ⟨1,rfl,(D).chart v • w,hCl w hw,by simp⟩
  exact bc_deck_chamber_cover_forces_local_deck t R x _ d heq hx V hV hZ _ hCover

/-- Chamber lifts are unique at literal interior points of the original
finite triangles. -/
theorem actual_bc_finite_deck_collision_at_tile_interior
    (v : Vertex (.inl t.val)) (z : ℍ) (hz : z ∈ interior triangleRegion)
    (x : ℍ) (d : Deck Γ) (heq : (d : PSL2) • x = (D).chart v • z)
    (hx : x ∈ closure (bcFiniteDevelopedTileInteriors t R)) : d = 1 :=
  bc_finite_chart_neighborhood_identity t R v (interior triangleRegion) isOpen_interior z hz
    (fun _ h => actual_bc_finite_closed_tile_in_closure t R v _ (interior_subset h)) x d heq hx

/-- Both tiles around a literal internal seam are in the same finite
chamber, so a chamber lift is unique there as well. -/
theorem actual_bc_finite_deck_collision_at_tree_seam
    (v w : Vertex (.inl t.val)) (j k : Fin 3) (h : AdjacentSides (.inl t.val) v j w k)
    (s : ℝ) (x : ℍ) (d : Deck Γ) (heq : (d : PSL2) • x = (D).chart v • sidePoint j s)
    (hx : x ∈ closure (bcFiniteDevelopedTileInteriors t R)) : d = 1 := by
  let c := vertexCentre (.inl t.val) v j + vertexCentre (.inl t.val) w k
  obtain ⟨U,hU,hS,hCover⟩ := actual_developed_seam_neighborhood j k c s
  apply bc_finite_chart_neighborhood_identity t R v U hU (sidePoint j s) hS _ x d heq hx
  intro z hz
  rcases hCover hz with hz | ⟨q,hq,rfl⟩
  · exact actual_bc_finite_closed_tile_in_closure t R v z hz
  · rw [←mul_smul,←chart_step D v w j k h]
    exact actual_bc_finite_closed_tile_in_closure t R w q hq

/-- At an original fold wall the only possible chamber lifts are the
same point and its literal paired point on the other wall. -/
theorem actual_bc_finite_deck_collision_at_fold
    (v : OpeningFoldIndex t.val) (positive : Bool) (s : ℝ)
    (x : ℍ) (d : Deck Γ)
    (heq : (d : PSL2) • x = (D).chart v.val • sidePoint (if positive then 1 else 2) s)
    (hx : x ∈ closure (bcFiniteDevelopedTileInteriors t R)) :
    d = 1 ∨ d = if positive then actualFiniteLeafDeck D R.geometry.holonomy v
      else (actualFiniteLeafDeck D R.geometry.holonomy v)⁻¹ := by
  let k : Fin 3 := if positive then 1 else 2
  let a := if positive then leafTranslation else leafTranslation⁻¹
  let g := if positive then actualFiniteLeafDeck D R.geometry.holonomy v
    else (actualFiniteLeafDeck D R.geometry.holonomy v)⁻¹
  have hLocal :
      ∃ U : Set ℍ, IsOpen U ∧ sidePoint k s ∈ U ∧
        U ⊆ triangleRegion ∪ (fun z : ℍ => a • z) '' triangleRegion := by
    cases positive
    · exact actual_developed_fold_neighborhood_left s
    · exact actual_developed_fold_neighborhood_right s
  obtain ⟨U,hU,hS,hCover⟩ := hLocal
  let V := (fun w : ℍ => (D).chart v.val • w) '' U
  have hV : IsOpen V := (Homeomorph.smul ((D).chart v.val)).isOpenMap _ hU
  have hZ : (D).chart v.val • sidePoint k s ∈ V := ⟨sidePoint k s,hS,rfl⟩
  have hg : (g : PSL2) = (D).chart v.val * a * ((D).chart v.val)⁻¹ := by
    cases positive
    · change ((D).chart v.val * leafTranslation * ((D).chart v.val)⁻¹)⁻¹ =
        (D).chart v.val * leafTranslation⁻¹ * ((D).chart v.val)⁻¹
      group
    · rfl
  have hLocalCover : V ⊆ ⋃ e ∈ ({1,g} : Set (Deck Γ)),
      (fun z : ℍ => (e : PSL2) • z) '' closure (bcFiniteDevelopedTileInteriors t R) := by
    rintro _ ⟨z,hz,rfl⟩
    rcases hCover hz with hz | ⟨q,hq,rfl⟩
    · exact mem_iUnion₂.mpr ⟨1,by simp,(D).chart v.val • z,
        actual_bc_finite_closed_tile_in_closure t R v.val z hz,by simp⟩
    · refine mem_iUnion₂.mpr ⟨g,by simp,(D).chart v.val • q,
        actual_bc_finite_closed_tile_in_closure t R v.val q hq,?_⟩
      change (g : PSL2) • ((D).chart v.val • q) = (D).chart v.val • (a • q)
      rw [hg,mul_smul,mul_smul,inv_smul_smul]
  simpa only [mem_insert_iff,mem_singleton_iff,g] using
    bc_deck_chamber_cover_forces_local_deck t R x _ d heq hx V hV hZ _ hLocalCover

end WP.V5.Brownian.BC.FiniteForestGeometry
