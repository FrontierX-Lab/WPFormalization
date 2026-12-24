import Papers.WP.Proof.Local.DisjointCarriers.GraphSeamBoundaryReturns
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphAxes
import Papers.WP.Proof.Geometry.ActualCoreInterior.Convex

/-! The connected components of the exact seam complement are the
projections of the original piece interiors on the same placed quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 340000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.ConvexDomain GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup)

local notation "V[" e "]" => D.edgeVertex e
local notation "C[" c "]" => coreDomain (ρ c).val.hom.range

def projectedSideAxes : Set (OrbitSurface Γ) :=
  ⋃ e : Fin r × Fin 2, projection Γ '' F.placedAxis q e

def projectedPieceInterior (c : Fin D.components) : Set (OrbitSurface Γ) :=
  projection Γ '' placedInterior (ρ := ρ) q c

theorem projectedPieceInterior_open (c : Fin D.components) :
    IsOpen (projectedPieceInterior (ρ := ρ) q Γ c) :=
  (isOpenQuotientMap_projection Γ).isOpenMap _
    ((Homeomorph.smul (q c)).isOpenMap _ isOpen_interior)

theorem projectedPieceInterior_connected (c : Fin D.components) :
    IsConnected (projectedPieceInterior (ρ := ρ) q Γ c) := by
  have hPre := WP.V5.Stage1.CoreInterior.geodesic_convex_interior_preconnected
    C[c] (coreDomain_convex _)
  exact ⟨((ρ c).property.core_interior_nonempty.image _).image _,
    (hPre.image _ (Homeomorph.smul (q c)).continuous.continuousOn).image _
      (continuous_projection Γ).continuousOn⟩

private theorem placed_axis_not_in_interior (e : Fin r × Fin 2) {z : ℍ}
    (hz : z ∈ F.placedAxis q e) :
    z ∉ placedInterior (ρ := ρ) q (V[e]) := by
  rintro hInside
  obtain ⟨y,hy,rfl⟩ := hz
  have hI := (Homeomorph.smul (q (V[e]))).injective.mem_set_image.mp hInside
  exact (F.axis_in_marked_frontier e hy).2 hI

theorem projectedPieceInterior_subset_seam_compl
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (c : Fin D.components) :
    projectedPieceInterior (ρ := ρ) q Γ c ⊆ (F.projectedSideAxes q Γ)ᶜ := by
  rintro _ ⟨y,hy,rfl⟩ hSeam
  obtain ⟨e,z,hz,hEq⟩ := mem_iUnion.mp hSeam
  obtain ⟨g,hg⟩ := (projection_eq_iff Γ z y).mp hEq
  have hIn : (g : PSL2) ∈ GraphSeam.generated (F.nativeAlgebra q) := hDeck ▸ g.property
  have hzClosure : z ∈ closure ((F.nativeGeometry q).interior (V[e])) := by
    change z ∈ closure (placedInterior (ρ := ρ) q (V[e]))
    rw [placedInterior_closure]
    exact F.placedAxis_subset_closedCore q e hz
  have hReturn := GraphSeam.ambient_closed_to_interior_return (F.nativeGeometry q)
    hPaths hIn hzClosure (hg.symm ▸ hy)
  exact F.placed_axis_not_in_interior q e hz hReturn.2.2

theorem projectedPieceInterior_disjoint
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    {a b : Fin D.components} (hab : a ≠ b) :
    Disjoint (projectedPieceInterior (ρ := ρ) q Γ a) (projectedPieceInterior (ρ := ρ) q Γ b) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,hEq⟩
  obtain ⟨g,hg⟩ := (projection_eq_iff Γ z y).mp hEq
  have hIn : (g : PSL2) ∈ GraphSeam.generated (F.nativeAlgebra q) := hDeck ▸ g.property
  exact hab (GraphSeam.ambient_interior_return (F.nativeGeometry q)
    hPaths hIn hz (hg.symm ▸ hy)).1

theorem projection_placed_frontier_mem_side_axes_of_child_atlas
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hAtlas : ChildCuffAtlas ρ) (c : Fin D.components)
    {z : ℍ} (hz : z ∈ frontier C[c]) :
    projection Γ (q c • z) ∈ F.projectedSideAxes q Γ := by
  obtain ⟨e,he,a,y,hy,ha⟩ := original_frontier_point_of_child_atlas (W₀ := W₀) (st := st) (x := x) (ρ := ρ) hAtlas c z hz
  subst c
  let g := (MulAut.conj (q (V[e]))) (a : PSL2)
  have hVertex : g ∈ (F.nativeAlgebra q).group (V[e]) := ⟨a,a.property,rfl⟩
  let d : Deck Γ := ⟨g,hDeck.symm ▸ Subgroup.subset_closure (Or.inl ⟨V[e],hVertex⟩)⟩
  have hd : d • (q (V[e]) • y) = q (V[e]) • z := by
    change g • (q (V[e]) • y) = q (V[e]) • z
    simp only [g,MulAut.conj_apply,mul_smul,inv_smul_smul,ha]
  have hyAxis : q (V[e]) • y ∈ F.placedAxis q e := by
    refine ⟨y,?_,rfl⟩
    rwa [← F.axis_exact e.1 e.2]
  exact mem_iUnion.mpr ⟨e,_,hyAxis,(projection_smul Γ d _).symm.trans (congrArg (projection Γ) hd)⟩

theorem projection_placed_frontier_mem_side_axes
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (c : Fin D.components)
    {z : ℍ} (hz : z ∈ frontier C[c]) :
    projection Γ (q c • z) ∈ F.projectedSideAxes q Γ :=
  F.projection_placed_frontier_mem_side_axes_of_child_atlas q Γ hDeck
    (fun i => hAtlas _ _ _ (ρ i)) c hz

/-- Cutting the original quotient along all named cuffs leaves precisely
the open union of the placed original piece interiors. -/
theorem complement_projectedSideAxes_eq_union_of_child_atlas
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ChildCuffAtlas ρ)
    (root : Fin D.components) :
    (F.projectedSideAxes q Γ)ᶜ = ⋃ c, projectedPieceInterior (ρ := ρ) q Γ c := by
  apply Subset.antisymm _ (iUnion_subset (F.projectedPieceInterior_subset_seam_compl q Γ hDeck hPaths))
  intro p hp
  obtain ⟨z,rfl⟩ := projection_surjective Γ p
  obtain ⟨c,g,y,hy,hAt⟩ := F.actual_prescribed_graph_core_cover_of_child_atlas q hAtlas root z
  let d : Deck Γ := ⟨g,hDeck.symm ▸ g.property⟩
  have hProj : projection Γ (q c • y) = projection Γ z :=
    (projection_smul Γ d _).symm.trans (congrArg (projection Γ) hAt)
  by_cases hi : y ∈ interior C[c]
  · exact mem_iUnion.mpr ⟨c,_,⟨y,hi,rfl⟩,hProj⟩
  have hf : y ∈ frontier C[c] := ⟨subset_closure hy,hi⟩
  exact (hp (hProj ▸ F.projection_placed_frontier_mem_side_axes_of_child_atlas q Γ hDeck hAtlas c hf)).elim

theorem complement_projectedSideAxes_eq_union
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas)
    (root : Fin D.components) :
    (F.projectedSideAxes q Γ)ᶜ = ⋃ c, projectedPieceInterior (ρ := ρ) q Γ c :=
  F.complement_projectedSideAxes_eq_union_of_child_atlas q Γ hDeck hPaths
    (fun i => hAtlas _ _ _ (ρ i)) root

/-- Every projected original interior is a full connected component of
the seam complement in the literal parent surface topology. -/
theorem connectedComponentIn_projectedSideAxes_compl
    (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hPaths : ∀ a b : Fin D.components, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root c : Fin D.components)
    {p : OrbitSurface Γ} (hp : p ∈ projectedPieceInterior (ρ := ρ) q Γ c) :
    connectedComponentIn (F.projectedSideAxes q Γ)ᶜ p =
      projectedPieceInterior (ρ := ρ) q Γ c := by
  let U := projectedPieceInterior (ρ := ρ) q Γ
  let other : Set (OrbitSurface Γ) := ⋃ d : {d // d ≠ c}, U d
  have hIn := F.projectedPieceInterior_subset_seam_compl q Γ hDeck hPaths c
  have hpCompl := hIn hp
  apply Subset.antisymm _
    ((projectedPieceInterior_connected (ρ := ρ) q Γ c).isPreconnected.subset_connectedComponentIn hp hIn)
  have hOther : IsOpen other := isOpen_iUnion (fun d => projectedPieceInterior_open q Γ d)
  have hDisjoint : Disjoint (U c) other :=
    disjoint_iUnion_right.mpr fun d => F.projectedPieceInterior_disjoint q Γ hDeck hPaths (Ne.symm d.property)
  have hSub : connectedComponentIn (F.projectedSideAxes q Γ)ᶜ p ⊆ U c ∪ other := by
    intro a ha
    have ha' := connectedComponentIn_subset _ _ ha
    rw [F.complement_projectedSideAxes_eq_union q Γ hDeck hPaths hAtlas root] at ha'
    obtain ⟨d,hd⟩ := mem_iUnion.mp ha'
    by_cases hc : d = c
    · exact Or.inl (hc ▸ hd)
    exact Or.inr (mem_iUnion.mpr ⟨⟨d,hc⟩,hd⟩)
  exact IsPreconnected.subset_left_of_subset_union
    (projectedPieceInterior_open q Γ c) hOther hDisjoint hSub
    ⟨p,mem_connectedComponentIn hpCompl,hp⟩ isPreconnected_connectedComponentIn

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
