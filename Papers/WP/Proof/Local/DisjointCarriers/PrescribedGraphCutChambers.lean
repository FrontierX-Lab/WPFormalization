import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphParentWaists
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCutInteriors
import Papers.WP.Proof.Local.CutNielsen.Scope

/-! The original named waist cut has exactly the placed original
convex chambers, with their actual matrix stabilizer subgroups. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 190000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree WP.V5.Local.CutNielsen
open WP.V5.Local.CosetUnfolding WP.V5.Local.CoreCover GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)

local notation "C[" i "]" => placedClosedCore (ρ := ρ) q i
local notation "U[" i "]" => placedInterior (ρ := ρ) q i
local notation "J" => F.nativeAlgebra q
local notation "H" => GraphSeam.generated (F.nativeAlgebra q)
local notation "O" => cutOpen Γ cut

private lemma placedCore_closed (i : Fin D.components) : IsClosed C[i] :=
  (Homeomorph.smul (q i)).isClosedMap _ (coreDomain_closed _)

private lemma placedCore_interior (i : Fin D.components) : interior C[i] = U[i] :=
  ((Homeomorph.smul (q i)).image_interior _).symm

private lemma placedCore_interior_preconnected (i : Fin D.components) :
    IsPreconnected U[i] :=
  (WP.V5.Stage1.CoreInterior.geodesic_convex_interior_preconnected _
    (coreDomain_convex (ρ i).val.hom.range)).image _
      (Homeomorph.smul (q i)).continuous.continuousOn

include F in
/-- The true downstairs cut from the constructed parent axes consists
of exactly the projections of the original labelled half-sides. -/
theorem downstairsCut_eq_projectedSideAxes
    (hRange : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
    (hSide : ∀ e, projection Γ '' F.placedAxis q (e,0) = pslAxisTrace Γ (cut e)) :
    downstairsCut Γ cut = F.projectedSideAxes q Γ := by
  have hOne (e : Fin r) : projection Γ '' F.placedAxis q (e,1) = pslAxisTrace Γ (cut e) :=
    congrArg (fun L : Set ℍ => projection Γ '' L) (hRange e).symm
  ext p
  constructor
  · intro hp
    obtain ⟨e,he⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨(e,1),(hOne e).symm ▸ he⟩
  · intro hp
    obtain ⟨⟨e,j⟩,he⟩ := mem_iUnion.mp hp
    fin_cases j
    · exact mem_iUnion.mpr ⟨e,hSide e ▸ he⟩
    · exact mem_iUnion.mpr ⟨e,hOne e ▸ he⟩

private theorem placedInterior_subset_cutOpen
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (i : Fin D.components) : U[i] ⊆ O := by
  intro z hz
  change projection Γ z ∉ downstairsCut Γ cut
  rw [hAxes]
  have hMem : projection Γ z ∈ projectedPieceInterior (ρ := ρ) q Γ i := ⟨z,hz,rfl⟩
  exact F.projectedPieceInterior_subset_seam_compl q Γ hDeck hConnect i hMem

private theorem placedFrontier_disjoint_cutOpen
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ)
    (i : Fin D.components) : Disjoint (frontier C[i]) O := by
  apply Set.disjoint_left.mpr
  intro z hz ho
  change projection Γ z ∉ downstairsCut Γ cut at ho
  rw [hAxes] at ho
  change z ∈ frontier ((Homeomorph.smul (q i)) '' coreDomain (ρ i).val.hom.range) at hz
  rw [← (Homeomorph.smul (q i)).image_frontier] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  exact ho (F.projection_placed_frontier_mem_side_axes_of_child_atlas q Γ hDeck hAtlas i hy)

/-- A placed original interior is the entire connected chamber of the
true upstairs cut, and its closure is the original closed core. -/
theorem placed_core_eq_cut_chamber_of_child_atlas
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ)
    (i : Fin D.components) {z : ℍ} (hz : z ∈ U[i]) :
    ∃ c : Vertex Γ cut, componentRegion Γ cut c = U[i] ∧
      closure (componentRegion Γ cut c) = C[i] := by
  let hOpen := F.placedInterior_subset_cutOpen q Γ cut hDeck hConnect hAxes i
  let c : Vertex Γ cut := ConnectedComponents.mk (⟨z,hOpen hz⟩ : CutPoint Γ cut)
  have hRegion : componentRegion Γ cut c = connectedComponentIn O z := by
    rw [connectedComponentIn_eq_image (hOpen hz)]
    ext y
    constructor
    · rintro ⟨hy,hc⟩
      exact ⟨⟨y,hy⟩,ConnectedComponents.coe_eq_coe'.mp hc,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,ConnectedComponents.coe_eq_coe'.mpr hy⟩
  have hConnected : connectedComponentIn O z = U[i] := by
    apply Subset.antisymm _
      ((placedCore_interior_preconnected (ρ := ρ) q i).subset_connectedComponentIn hz hOpen)
    have hSub : connectedComponentIn O z ⊆ U[i] ∪ C[i]ᶜ := by
      intro y hy
      by_cases hyC : y ∈ C[i]
      · left
        rw [← placedCore_interior (ρ := ρ) q i]
        exact (mem_interior_iff_notMem_frontier hyC).mpr fun hyF =>
          Set.disjoint_left.mp (F.placedFrontier_disjoint_cutOpen q Γ cut hDeck hAxes hAtlas i) hyF
            (connectedComponentIn_subset _ _ hy)
      · exact Or.inr hyC
    have hDis : Disjoint U[i] C[i]ᶜ := by
      rw [← placedCore_interior (ρ := ρ) q i]
      exact Set.disjoint_left.mpr (fun _ hy hn => hn (interior_subset hy))
    have hU : IsOpen U[i] := by
      rw [← placedCore_interior (ρ := ρ) q i]
      exact isOpen_interior
    exact IsPreconnected.subset_left_of_subset_union hU
      (placedCore_closed (ρ := ρ) q i).isOpen_compl hDis hSub
      ⟨z,mem_connectedComponentIn (hOpen hz),hz⟩ isPreconnected_connectedComponentIn
  have he := hRegion.trans hConnected
  exact ⟨c,he,he ▸ placedInterior_closure (ρ := ρ) q i⟩

theorem placed_core_eq_cut_chamber
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas)
    (i : Fin D.components) {z : ℍ} (hz : z ∈ U[i]) :
    ∃ c : Vertex Γ cut, componentRegion Γ cut c = U[i] ∧
      closure (componentRegion Γ cut c) = C[i] :=
  F.placed_core_eq_cut_chamber_of_child_atlas q Γ cut hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) i hz

/-- The chamber group is the prescribed conjugated child group as an
actual subgroup of PSL₂. -/
theorem original_component_group_eq_placed
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (i : Fin D.components) (c : Vertex Γ cut)
    (hRegion : componentRegion Γ cut c = U[i]) :
    Deck (componentSurface Γ cut c) = (J).group i := by
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut c
  have hzU : z ∈ U[i] := hRegion ▸ hz
  ext g
  constructor
  · intro hg
    obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hg
    have hMap := (mem_componentStabilizer_iff_region Γ cut c a).mp ha
    have haz : (a : PSL2) • z ∈ componentRegion Γ cut c := hMap.subset ⟨z,hz,rfl⟩
    have hGen : (a : PSL2) ∈ GraphSeam.generated (F.nativeAlgebra q) := hDeck ▸ a.property
    let P := F.nativeGeometry q
    have hZ : z ∈ P.interior i := hzU
    have hA : (a : PSL2) • z ∈ P.interior i := by
      change (a : PSL2) • z ∈ U[i]
      rwa [← hRegion]
    exact (GraphSeam.ambient_interior_return P hConnect hGen hZ hA).2
  · intro hg
    let a : Deck Γ := ⟨g,hDeck.symm ▸ Subgroup.subset_closure (Or.inl ⟨i,hg⟩)⟩
    refine Subgroup.mem_map.mpr ⟨a,?_,rfl⟩
    apply mem_componentStabilizer_of_point Γ cut c a z hz
    rw [hRegion]
    exact (F.nativeGeometry q).preserves i ⟨g,hg⟩ z hzU

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
