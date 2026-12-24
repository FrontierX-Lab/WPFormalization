import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCChamberBoundary
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginActualAtlasDepth
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLocallyFiniteTileMap

/-! The exact closed overlap of two original developed tiles is one named tree seam
or one named folded-leaf seam of the actual deck atlas. -/

noncomputable section
set_option quotPrecheck false
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead GraftDeterministic SideDevelopment VertexRoot
open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian.BC.Geometry
open WP.V5.Brownian.BC.Geometry.ActualFiniteWPLocallyFiniteTileMap
open WP.Geometry.HyperbolicGaussBonnet

variable (t : StrictFiniteTree 0) (R : FiniteRealization t.val)

local notation "V" => Vertex (.inl t.val)
local notation "D" => R.geometry.atlas
local notation "Γ" => actualGroup R.geometry.atlas R.geometry.holonomy
local notation "Addr" => V × Deck Γ

/-- The actual developing chart composed with the named original deck action. -/
def actualFiniteWPTilePlacement (a : Addr) : ℍ ≃ₜ ℍ :=
  Homeomorph.smul ((a.2 : PSL2) * (D).chart a.1)

local notation "Put" => actualFiniteWPTilePlacement t R

theorem actual_finite_wp_tile_placement (a : Addr) (z : ℍ) :
    Put a z = (a.2 : PSL2) • ((D).chart a.1 • z) := by
  change ((a.2 : PSL2) * (D).chart a.1) • z = _
  exact mul_smul _ _ _

/-- The exact closed lifted tile of the original finite atlas. -/
def actualFiniteWPClosedTile (a : Addr) : Set ℍ := Put a '' triangleRegion

local notation "Tile" => actualFiniteWPClosedTile t R

private theorem tile_closed (a : Addr) : IsClosed (Tile a) :=
  (Put a).isClosedMap _ (isClosed_closedSemiIdealTriangle _ _ _ _)

private theorem tile_locallyFinite : LocallyFinite Tile := by
  convert actual_finite_atlas_locallyFinite t R using 2
  ext z
  simp only [actualFiniteWPClosedTile,actual_finite_wp_tile_placement]

private theorem tile_cover (z : ℍ) : ∃ a : Addr, z ∈ Tile a := by
  obtain ⟨v,q,g,rfl⟩ := actual_finite_atlas_cover t R z
  exact ⟨(v,g),q.val,q.property,actual_finite_wp_tile_placement t R (v,g) q.val⟩

private theorem tile_dense (a : Addr) : Tile a ⊆ closure (interior (Tile a)) := by
  rw [actualFiniteWPClosedTile,← (Put a).image_interior,← (Put a).image_closure]
  apply image_mono
  exact (triangleRegion_subset_closure_developedInterior.trans
    (closure_mono (interior_maximal developedTriangleInterior_subset
      isOpen_developedTriangleInterior)))

private theorem tile_disjoint :
    Pairwise fun a b : Addr => Disjoint (interior (Tile a)) (interior (Tile b)) := by
  intro a b hab
  rw [actualFiniteWPClosedTile,actualFiniteWPClosedTile,← (Put a).image_interior,
    ← (Put b).image_interior]
  simpa only [actual_finite_wp_tile_placement] using actual_finite_atlas_interiors_disjoint t R hab

/-- All actual lifted tiles form a locally finite closed cover with their original addresses. -/
theorem actual_finite_wp_atlas_closed_cover :
    (∀ z : ℍ, ∃ a : Addr, z ∈ Tile a) ∧ LocallyFinite Tile ∧ (∀ a, IsClosed (Tile a)) :=
  ⟨tile_cover t R,tile_locallyFinite t R,tile_closed t R⟩

/-- The literal tree seam equivalence with the actual centers in either order. -/
theorem actual_finite_wp_paired_readout (a : Addr) (w : V) (j k : Fin 3)
    (h : Paired (.inl t.val) a.1 j w k) (s : ℝ) :
    Put a (sidePoint j s) = Put (w,a.2) (sidePoint k
      (vertexCentre (.inl t.val) a.1 j + vertexCentre (.inl t.val) w k - s)) := by
  simp only [actual_finite_wp_tile_placement]
  rcases h with h | h
  · rw [(D).edge_match _ _ _ _ s h]
  · let c := vertexCentre (.inl t.val) a.1 j + vertexCentre (.inl t.val) w k
    have hE := (D).edge_match w a.1 k j (c-s) h
    rw [show vertexCentre (.inl t.val) w k + vertexCentre (.inl t.val) a.1 j - (c-s) = s by
      dsimp [c]; ring] at hE
    exact congrArg ((a.2 : PSL2) • ·) hE.symm

private theorem paired_transition (a : Addr) (w : V) (j k : Fin 3)
    (h : Paired (.inl t.val) a.1 j w k) :
    let c := vertexCentre (.inl t.val) a.1 j + vertexCentre (.inl t.val) w k
    ∀ x : ℍ, Put a (developingStep j k c • x) = Put (w,a.2) x := by
  intro c x
  have hE : (D).chart a.1 = (D).chart w * seamMap j k c := by
    apply psl_eq_of_agree_two _ _ (sidePoint j 0) (sidePoint j 1)
      (fun hEq => zero_ne_one (sidePoint_injective j hEq))
    all_goals
      rw [mul_smul,seamMap_smul]
      apply (MulAction.injective (a.2 : PSL2))
      simpa only [actual_finite_wp_tile_placement,c] using
        actual_finite_wp_paired_readout t R a w j k h _
  rw [actual_finite_wp_tile_placement,actual_finite_wp_tile_placement,hE,mul_smul,
    developingStep,smul_inv_smul]

/-- The chart of the literal positive or negative adjacent fold. -/
def actualFiniteWPFoldNeighbor (a : Addr) (v : OpeningFoldIndex t.val) (positive : Bool) : Addr :=
  (a.1,a.2 * if positive then actualFiniteLeafDeck D R.geometry.holonomy v
    else (actualFiniteLeafDeck D R.geometry.holonomy v)⁻¹)

local notation "Neighbor" => actualFiniteWPFoldNeighbor t R

private theorem fold_placement (a : Addr) (v : OpeningFoldIndex t.val) (hv : v.val = a.1)
    (positive : Bool) (z : ℍ) :
    Put (Neighbor a v positive) z = Put a ((if positive then leafTranslation
      else leafTranslation⁻¹) • z) := by
  cases positive
  · have hg : ((actualFiniteLeafDeck D R.geometry.holonomy v : Deck Γ) : PSL2) =
          (D).chart a.1 * leafTranslation * ((D).chart a.1)⁻¹ := by
        change (D).chart v.val * leafTranslation * ((D).chart v.val)⁻¹ = _
        rw [hv]
    simp only [actual_finite_wp_tile_placement,actualFiniteWPFoldNeighbor,Bool.false_eq_true,
      ite_false,Subgroup.coe_mul,Subgroup.coe_inv]
    rw [hg,show (((D).chart a.1 * leafTranslation * ((D).chart a.1)⁻¹)⁻¹) =
      (D).chart a.1 * leafTranslation⁻¹ * ((D).chart a.1)⁻¹ by group]
    simp only [mul_smul,inv_smul_smul]
  · have hg : ((actualFiniteLeafDeck D R.geometry.holonomy v : Deck Γ) : PSL2) =
          (D).chart a.1 * leafTranslation * ((D).chart a.1)⁻¹ := by
        change (D).chart v.val * leafTranslation * ((D).chart v.val)⁻¹ = _
        rw [hv]
    simp only [actual_finite_wp_tile_placement,actualFiniteWPFoldNeighbor,ite_true,
      Subgroup.coe_mul,hg,mul_smul,inv_smul_smul]

/-- The exact reversed arclength parameter on the other side of the original folded leaf. -/
theorem actual_finite_wp_fold_readout (a : Addr) (v : OpeningFoldIndex t.val) (hv : v.val = a.1)
    (positive : Bool) (s : ℝ) :
    Put a (sidePoint (if positive then 1 else 2) s) =
      Put (Neighbor a v positive) (sidePoint (if positive then 2 else 1) (-s)) := by
  rw [fold_placement t R a v hv positive]
  congr 1
  cases positive
  · change sidePoint 2 s = leafTranslation⁻¹ • sidePoint 1 (-s)
    rw [←leafTranslation_seam (-s),inv_smul_smul,neg_neg]
  · exact (leafTranslation_seam s).symm

private theorem index_in_local_cover (a b c : Addr) (q r : Triangle)
    (h : Put b r.val = Put a q.val)
    (U : Set ℍ) (hU : IsOpen U) (hq : q.val ∈ U)
    (hCover : Put a '' U ⊆ Tile a ∪ Tile c) : b = a ∨ b = c := by
  have hV : IsOpen (Put a '' U) := (Put a).isOpenMap _ hU
  have hP : Put a q.val ∈ Tile b := ⟨r.val,r.property,h⟩
  have hCov : Put a '' U ⊆ ⋃ i ∈ ({a,c} : Set Addr), Tile i := by
    intro z hz
    rcases hCover hz with ha | hc
    · exact mem_iUnion₂.mpr ⟨a,by simp,ha⟩
    · exact mem_iUnion₂.mpr ⟨c,by simp,hc⟩
  have hB := tile_mem_local_cover Tile (tile_dense t R) (tile_disjoint t R) hP hV
    ⟨q.val,hq,rfl⟩ _ hCov
  simpa only [mem_insert_iff,mem_singleton_iff] using hB

/-- A coincidence of two developed finite points has its exact seam coordinates. -/
theorem actual_finite_wp_atlas_tile_overlap (a b : Addr) (q r : Triangle)
    (h : Put b r.val = Put a q.val) :
    (b = a ∧ r = q) ∨
      (∃ (w : V) (j k : Fin 3) (s : ℝ), Paired (.inl t.val) a.1 j w k ∧
        b = (w,a.2) ∧ q.val = sidePoint j s ∧
        r.val = sidePoint k (vertexCentre (.inl t.val) a.1 j +
          vertexCentre (.inl t.val) w k - s)) ∨
      (∃ (v : OpeningFoldIndex t.val) (positive : Bool) (s : ℝ), v.val = a.1 ∧
        b = Neighbor a v positive ∧ q.val = sidePoint (if positive then 1 else 2) s ∧
        r.val = sidePoint (if positive then 2 else 1) (-s)) := by
  by_cases hEq : b = a
  · subst b
    exact Or.inl ⟨rfl,Subtype.ext ((Put a).injective h)⟩
  rcases trianglePoint_interior_or_side q with hInt | ⟨j,s,hSide⟩
  · have hOpen : q.val ∈ interior triangleRegion :=
      interior_maximal developedTriangleInterior_subset isOpen_developedTriangleInterior hInt
    have hCov : Put a '' interior triangleRegion ⊆ Tile a ∪ Tile a :=
      fun _ hz => Or.inl (image_mono interior_subset hz)
    exact ((index_in_local_cover t R a b a q r h _ isOpen_interior hOpen hCov).elim hEq hEq).elim
  have hZ : q.val = sidePoint j s := hSide.symm
  rcases bc_finite_side_paired_or_fold t a.1 j with ⟨w,k,hPair⟩ | ⟨hv,hj⟩
  · let c := vertexCentre (.inl t.val) a.1 j + vertexCentre (.inl t.val) w k
    obtain ⟨U,hU,hS,hCover⟩ := actual_developed_seam_neighborhood j k c s
    have hCov : Put a '' U ⊆ Tile a ∪ Tile (w,a.2) := by
      rintro _ ⟨x,hX,rfl⟩
      rcases hCover hX with hX | ⟨y,hY,rfl⟩
      · exact Or.inl ⟨x,hX,rfl⟩
      · exact Or.inr ⟨y,hY,(paired_transition t R a w j k hPair y).symm⟩
    have hb := (index_in_local_cover t R a b (w,a.2) q r h U hU
      (hZ.symm ▸ hS) hCov).resolve_left hEq
    have hr : r.val = sidePoint k (c-s) := by
      apply (Put (w,a.2)).injective
      rw [←hb,h,hZ,hb]
      exact actual_finite_wp_paired_readout t R a w j k hPair s
    exact Or.inr (Or.inl ⟨w,j,k,s,hPair,hb,hZ,hr⟩)
  · let v : OpeningFoldIndex t.val := ⟨a.1,hv⟩
    have hV : v.val = a.1 := rfl
    obtain ⟨positive,hP⟩ : ∃ positive : Bool, j = if positive then 1 else 2 := by
      fin_cases j
      · exact (hj rfl).elim
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
    have hN : ∃ U : Set ℍ, IsOpen U ∧ sidePoint (if positive then 1 else 2) s ∈ U ∧
        U ⊆ triangleRegion ∪ (fun z : ℍ =>
          (if positive then leafTranslation else leafTranslation⁻¹) • z) '' triangleRegion := by
      cases positive
      · exact actual_developed_fold_neighborhood_left s
      · exact actual_developed_fold_neighborhood_right s
    rw [hP] at hZ
    obtain ⟨U,hU,hS,hCover⟩ := hN
    have hCov : Put a '' U ⊆ Tile a ∪ Tile (Neighbor a v positive) := by
      rintro _ ⟨x,hX,rfl⟩
      rcases hCover hX with hX | ⟨y,hY,rfl⟩
      · exact Or.inl ⟨x,hX,rfl⟩
      · exact Or.inr ⟨y,hY,fold_placement t R a v hV positive y⟩
    have hb := (index_in_local_cover t R a b (Neighbor a v positive) q r h U hU
      (hZ.symm ▸ hS) hCov).resolve_left hEq
    have hr : r.val = sidePoint (if positive then 2 else 1) (-s) := by
      apply (Put (Neighbor a v positive)).injective
      rw [←hb,h,hZ,hb,actual_finite_wp_fold_readout t R a v hV positive]
    exact Or.inr (Or.inr ⟨v,positive,s,hV,hb,hZ,hr⟩)

end WP.V5.Brownian.BC.FiniteForestGeometry
