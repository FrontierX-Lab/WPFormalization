import Papers.WP.Proof.Geometry.ActualFiniteGeodesicCutLifts
import Papers.WP.Proof.Geometry.ActualConvexDomainOrbitSubspace
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise
open Set Metric

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge
variable (Δ : Subgroup SL(2, ℝ))

/-- The actual upstairs complement of the actual finite set of original traces. -/
def cutOpen (F : Finset (Classes.Primitive Δ)) : Set ℍ := (upstairsCut Δ F)ᶜ

/-- A genuine connected component, with no supplied domain or boundary model. -/
def cutComponent (F : Finset (Classes.Primitive Δ)) (z : ℍ) : Set ℍ :=
  connectedComponentIn (cutOpen Δ F) z

/-- The actual component's setwise stabilizer, not an arbitrary group with desired properties. -/
def pieceStabilizer (F : Finset (Classes.Primitive Δ)) (z : ℍ) : Subgroup Δ :=
  MulAction.stabilizer Δ (cutComponent Δ F z)

/-- Its literal image in the original matrix group. -/
def pieceGroup (F : Finset (Classes.Primitive Δ)) (z : ℍ) : Subgroup SL(2, ℝ) :=
  (pieceStabilizer Δ F z).map Δ.subtype

/-- The intrinsic closed lift is the closure upstairs, not closure in the ambient quotient. -/
def pieceDomain (F : Finset (Classes.Primitive Δ)) (z : ℍ) : Set ℍ :=
  closure (cutComponent Δ F z)

lemma cutOpen_invariant (F : Finset (Classes.Primitive Δ)) (γ : Δ) (x : ℍ) :
    γ • x ∈ cutOpen Δ F ↔ x ∈ cutOpen Δ F := by
  exact not_congr (upstairsCut_invariant Δ F γ x)

lemma image_cutOpen (F : Finset (Classes.Primitive Δ)) (γ : Δ) :
    (fun x : ℍ => γ • x) '' cutOpen Δ F = cutOpen Δ F := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (cutOpen_invariant Δ F γ y).mpr hy
  · intro hx
    exact ⟨γ⁻¹ • x, (cutOpen_invariant Δ F γ⁻¹ x).mpr hx, smul_inv_smul γ x⟩

lemma cutComponent_subset (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    cutComponent Δ F z ⊆ cutOpen Δ F := connectedComponentIn_subset _ _

lemma mem_cutComponent (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) : z ∈ cutComponent Δ F z := mem_connectedComponentIn hz

lemma cutComponent_eq_of_mem (F : Finset (Classes.Primitive Δ)) (z x : ℍ)
    (hx : x ∈ cutComponent Δ F z) : cutComponent Δ F z = cutComponent Δ F x :=
  connectedComponentIn_eq hx

lemma image_cutComponent_subset (F : Finset (Classes.Primitive Δ)) (γ : Δ) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    (fun x : ℍ => γ • x) '' cutComponent Δ F z ⊆ cutComponent Δ F (γ • z) := by
  have h := (continuous_const_smul γ).continuousOn.image_connectedComponentIn_subset hz
  simpa only [cutComponent, image_cutOpen] using h

/-- Actual deck action permutes the actual complement components. -/
theorem image_cutComponent (F : Finset (Classes.Primitive Δ)) (γ : Δ) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    (fun x : ℍ => γ • x) '' cutComponent Δ F z = cutComponent Δ F (γ • z) := by
  apply (image_cutComponent_subset Δ F γ z hz).antisymm
  intro x hx
  have hγz := (cutOpen_invariant Δ F γ z).mpr hz
  have hinv := image_cutComponent_subset Δ F γ⁻¹ (γ • z) hγz
    ⟨x, hx, rfl⟩
  refine ⟨γ⁻¹ • x, ?_, smul_inv_smul γ x⟩
  simpa only [inv_smul_smul] using hinv

/-- A deck element carrying one point of U back into U lies in its true stabilizer. -/
theorem mem_pieceStabilizer_of_point (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (γ : Δ) (x : ℍ) (hx : x ∈ cutComponent Δ F z)
    (hγx : γ • x ∈ cutComponent Δ F z) : γ ∈ pieceStabilizer Δ F z := by
  change (fun w : ℍ => γ • w) '' cutComponent Δ F z = cutComponent Δ F z
  calc
    _ = (fun w : ℍ => γ • w) '' cutComponent Δ F x :=
      congrArg _ (cutComponent_eq_of_mem Δ F z x hx)
    _ = cutComponent Δ F (γ • x) :=
      image_cutComponent Δ F γ x (cutComponent_subset Δ F z hx)
    _ = _ := (cutComponent_eq_of_mem Δ F z (γ • x) hγx).symm

lemma pieceGroup_le (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    pieceGroup Δ F z ≤ Δ := by
  intro g hg
  obtain ⟨γ, _, rfl⟩ := Subgroup.mem_map.mp hg
  exact γ.property

instance pieceGroup_discrete [DiscreteTopology Δ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) : DiscreteTopology (pieceGroup Δ F z) :=
  DiscreteTopology.of_subset inferInstance (pieceGroup_le Δ F z)

instance pieceGroup_free [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) : IsCancelSMul (pieceGroup Δ F z) ℍ where
  left_cancel' a b c h := (isometry_smul ℍ (a : SL(2, ℝ))).injective h
  right_cancel' a b x h := by
    apply Subtype.ext
    exact congrArg (fun g : Δ => (g : SL(2, ℝ))) (IsCancelSMul.right_cancel
      (⟨a, pieceGroup_le Δ F z a.property⟩ : Δ)
      (⟨b, pieceGroup_le Δ F z b.property⟩ : Δ) x h)

/-- Exact interior fibres in the new group coincide with the original ambient fibres. -/
theorem component_projection_eq_iff (F : Finset (Classes.Primitive Δ)) (z x y : ℍ)
    (hx : x ∈ cutComponent Δ F z) (hy : y ∈ cutComponent Δ F z) :
    OrbitSurface.projection (pieceGroup Δ F z) x =
        OrbitSurface.projection (pieceGroup Δ F z) y ↔
      OrbitSurface.projection Δ x = OrbitSurface.projection Δ y := by
  rw [OrbitSurface.projection_eq_iff, OrbitSurface.projection_eq_iff]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨⟨γ, pieceGroup_le Δ F z γ.property⟩, hγ⟩
  · rintro ⟨γ, hγ⟩
    have hpres := mem_pieceStabilizer_of_point Δ F z γ x hx (hγ.symm ▸ hy)
    exact ⟨⟨γ, Subgroup.mem_map.mpr ⟨γ, hpres, rfl⟩⟩, hγ⟩

lemma pieceDomain_closed (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    IsClosed (pieceDomain Δ F z) := isClosed_closure

/-- Closure invariance is proved for this internally constructed group and domain. -/
theorem pieceDomain_invariant (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    ConvexDomain.Invariant (pieceGroup Δ F z) (pieceDomain Δ F z) := by
  intro δ x hx
  obtain ⟨γ, hγ, he⟩ := Subgroup.mem_map.mp δ.property
  have hpres : (fun w : ℍ => (γ : SL(2, ℝ)) • w) '' cutComponent Δ F z =
      cutComponent Δ F z := hγ
  have himage : (fun w : ℍ => (γ : SL(2, ℝ)) • w) '' pieceDomain Δ F z =
      pieceDomain Δ F z := by
    change (Homeomorph.smul (γ : SL(2, ℝ))) '' closure (cutComponent Δ F z) = _
    rw [(Homeomorph.smul (γ : SL(2, ℝ))).image_closure]
    change closure ((fun w : ℍ => (γ : SL(2, ℝ)) • w) '' cutComponent Δ F z) =
      closure (cutComponent Δ F z)
    rw [hpres]
  have hd : (δ : SL(2, ℝ)) = γ := he.symm
  change (δ : SL(2, ℝ)) • x ∈ pieceDomain Δ F z
  rw [hd]
  exact himage.subset ⟨x, hx, rfl⟩

lemma cutComponent_open [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) : IsOpen (cutComponent Δ F z) :=
  (upstairsCut_closed Δ F).isOpen_compl.connectedComponentIn

lemma component_subset_interior_domain [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    cutComponent Δ F z ⊆ interior (pieceDomain Δ F z) :=
  interior_maximal subset_closure (cutComponent_open Δ F z)

lemma pieceDomain_interior_nonempty [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    (interior (pieceDomain Δ F z)).Nonempty :=
  ⟨z, component_subset_interior_domain Δ F z (mem_cutComponent Δ F z hz)⟩

/-- Taking the closure upstairs adds no other point of the actual open complement. -/
theorem pieceDomain_inter_cutOpen (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (hz : z ∈ cutOpen Δ F) :
    pieceDomain Δ F z ∩ cutOpen Δ F = cutComponent Δ F z := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxO⟩
    have hp : IsPreconnected (insert x (cutComponent Δ F z)) :=
      isPreconnected_connectedComponentIn.subset_closure
        (subset_insert x _) (insert_subset hx subset_closure)
    have hsub := hp.subset_connectedComponentIn
      (mem_insert_of_mem x (mem_cutComponent Δ F z hz))
      (insert_subset hxO (cutComponent_subset Δ F z))
    exact hsub (mem_insert x _)
  · intro x hx
    exact ⟨subset_closure hx, cutComponent_subset Δ F z hx⟩

/-- Any actual frontier point lies on the original pulled-back cut; no boundary is supplied. -/
theorem pieceDomain_frontier_subset_cut [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F) :
    frontier (pieceDomain Δ F z) ⊆ upstairsCut Δ F := by
  intro x hx
  by_contra hxc
  have hxD : x ∈ pieceDomain Δ F z :=
    (pieceDomain_closed Δ F z).closure_eq ▸ hx.1
  have hxU : x ∈ cutComponent Δ F z :=
    (pieceDomain_inter_cutOpen Δ F z hz).subset ⟨hxD, hxc⟩
  exact hx.2 (component_subset_interior_domain Δ F z hxU)

/-- Empty cut retains the complete ambient component. -/
@[simp] theorem cutComponent_empty (z : ℍ) : cutComponent Δ ∅ z = univ := by
  simp [cutComponent, cutOpen, upstairsCut, cutTrace, connectedComponentIn_univ]

@[simp] theorem pieceDomain_empty (z : ℍ) : pieceDomain Δ ∅ z = univ := by
  simp [pieceDomain]

/-- Empty cut retains the very same original subgroup, rather than adding a fake boundary. -/
@[simp] theorem pieceGroup_empty (z : ℍ) : pieceGroup Δ ∅ z = Δ := by
  apply (pieceGroup_le Δ ∅ z).antisymm
  intro g hg
  refine Subgroup.mem_map.mpr ⟨⟨g, hg⟩, ?_, rfl⟩
  change (⟨g, hg⟩ : Δ) • cutComponent Δ ∅ z = cutComponent Δ ∅ z
  simp

/-- The genuine subgroup-inclusion map between the two original orbit quotients. -/
def ambientMap (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    OrbitSurface (pieceGroup Δ F z) → OrbitSurface Δ := by
  refine Quotient.lift (OrbitSurface.projection Δ) ?_
  intro x y hxy
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff (pieceGroup Δ F z) x y).mp
    (Quotient.sound hxy)
  exact (OrbitSurface.projection_eq_iff Δ x y).mpr
    ⟨⟨γ, pieceGroup_le Δ F z γ.property⟩, hγ⟩

@[simp] theorem ambientMap_project (F : Finset (Classes.Primitive Δ)) (z x : ℍ) :
    ambientMap Δ F z (OrbitSurface.projection (pieceGroup Δ F z) x) =
      OrbitSurface.projection Δ x := rfl

lemma ambientMap_continuous (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Continuous (ambientMap Δ F z) := by
  have hq := (OrbitSurface.isOpenQuotientMap_projection (pieceGroup Δ F z)).isQuotientMap
  exact hq.continuous_iff.mpr (OrbitSurface.continuous_projection Δ)

lemma ambientMap_open (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    IsOpenMap (ambientMap Δ F z) := by
  intro S hS
  have he : ambientMap Δ F z '' S = OrbitSurface.projection Δ ''
      (OrbitSurface.projection (pieceGroup Δ F z) ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨x, rfl⟩ := OrbitSurface.projection_surjective (pieceGroup Δ F z) q
      exact ⟨x, hq, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨_, hx, rfl⟩
  rw [he]
  exact (OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap _
    (hS.preimage (OrbitSurface.continuous_projection (pieceGroup Δ F z)))

/-- The actual quotient image of U, before claiming interior(closure U)=U. -/
def componentOrbitImage (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Set (OrbitSurface (pieceGroup Δ F z)) :=
  OrbitSurface.projection (pieceGroup Δ F z) '' cutComponent Δ F z

def ambientComponentImage (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Set (OrbitSurface Δ) := OrbitSurface.projection Δ '' cutComponent Δ F z

/-- The literal restriction of the genuine ambient map, with the same projected point. -/
def componentMap (F : Finset (Classes.Primitive Δ)) (z : ℍ)
    (p : componentOrbitImage Δ F z) : ambientComponentImage Δ F z :=
  ⟨ambientMap Δ F z p.val, by
    obtain ⟨x, hx, he⟩ := p.property
    exact ⟨x, hx, he ▸ ambientMap_project Δ F z x⟩⟩

lemma componentMap_continuous (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Continuous (componentMap Δ F z) :=
  ((ambientMap_continuous Δ F z).comp continuous_subtype_val).subtype_mk _

lemma componentMap_bijective (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Function.Bijective (componentMap Δ F z) := by
  constructor
  · rintro ⟨p, x, hx, rfl⟩ ⟨q, y, hy, rfl⟩ he
    apply Subtype.ext
    exact (component_projection_eq_iff Δ F z x y hx hy).mpr
      (congrArg Subtype.val he)
  · rintro ⟨p, x, hx, rfl⟩
    exact ⟨⟨OrbitSurface.projection (pieceGroup Δ F z) x, ⟨x, hx, rfl⟩⟩, rfl⟩

lemma componentMap_open [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) : IsOpenMap (componentMap Δ F z) := by
  have hU : IsOpen (componentOrbitImage Δ F z) :=
    (OrbitSurface.isOpenQuotientMap_projection (pieceGroup Δ F z)).isOpenMap _
      (cutComponent_open Δ F z)
  exact ((ambientMap_open Δ F z).comp hU.isOpenEmbedding_subtypeVal.isOpenMap).codRestrict _

/-- The two actual U-quotients are homeomorphic, rather than only separately realizable. -/
def componentOrbitHomeomorph [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    componentOrbitImage Δ F z ≃ₜ ambientComponentImage Δ F z :=
  (isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(show IsOpenQuotientMap (componentMap Δ F z) from
      ⟨(componentMap_bijective Δ F z).2, componentMap_continuous Δ F z,
        componentMap_open Δ F z⟩).isQuotientMap,
      (componentMap_bijective Δ F z).1⟩).homeomorph (componentMap Δ F z)

/-- Its whole-point triangle uses the original ambient projection. -/
theorem componentOrbitHomeomorph_project [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (F : Finset (Classes.Primitive Δ)) (z x : ℍ) (hx : x ∈ cutComponent Δ F z) :
    ((componentOrbitHomeomorph Δ F z)
      ⟨OrbitSurface.projection (pieceGroup Δ F z) x, ⟨x, hx, rfl⟩⟩).val =
      OrbitSurface.projection Δ x := rfl

/-- The same ambient map on the entire internally constructed closed quotient piece. -/
def closedPieceAmbientMap (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    ConvexDomain.Space (pieceGroup Δ F z) (pieceDomain Δ F z) → OrbitSurface Δ :=
  fun p => ambientMap Δ F z p.val

lemma closedPieceAmbientMap_continuous (F : Finset (Classes.Primitive Δ)) (z : ℍ) :
    Continuous (closedPieceAmbientMap Δ F z) :=
  (ambientMap_continuous Δ F z).comp continuous_subtype_val

end WP.Geometry.HyperbolicModel.FiniteCut
