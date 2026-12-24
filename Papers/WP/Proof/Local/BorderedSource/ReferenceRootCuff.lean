import Papers.WP.Proof.Local.BorderedSource.ReferenceCutSplit
import Papers.WP.Proof.Local.BorderedSource.RootedCoreCoordinates
import Papers.WP.Proof.Local.CuspLabels.UniqueVertex
import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Critical.PantsClusterDomain

/-! The inherited positive boundary selects a component in the same
reference marking as the original cut and the original cusp labels. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (SimpleTrace intrinsicInterior intrinsicBoundary)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FN (PeripheralSystem IsPrimitiveDeck)
open WP.V5.Local.CoreCover WP.V5.Local.CuspLabels WP.V5.Local.CutTree
open WP.V5.Local.FullWordCut (axisSet_conjugate axisSet_inv)
open WP.V5.Local.CommonVertex
open WP.V5.Local.RootClosed (native_primitive_iff_psl primitive_map)
open WP.Critical.PantsCluster (intrinsic_interior_disjoint_boundary)
open WP.V5.Spectral (carrierBoundaryLengths)
universe u v

/-- Every lift of an inherited cuff avoids the original simple interior cut. -/
theorem marked_frontier_in_singletonCutOpen {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (C : CoreCoordinateRealization B.surface Γ) (γ : B.curves.Primitive)
    (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    frontier (coreDomain Γ.val.group) ⊆ cutOpen Γ (fun _ : Fin 1 => a) := by
  dsimp only
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let H := coreDomain Γ.val.group
  intro z hz
  have hzCore : z ∈ H := by
    have h := frontier_subset_closure hz
    rwa [(coreDomain_closed Γ.val.group).closure_eq] at h
  let p : CorePoint Γ := ⟨projection Γ z,⟨z,hzCore,rfl⟩⟩
  have hBd : C.point p ∈ intrinsicBoundary B := by
    have hImage : C.coordinate • z ∈ frontier B.surface.domain := by
      let E : ℍ ≃ₜ ℍ := Homeomorph.smul C.coordinate
      rw [C.domain_eq]
      change E z ∈ frontier (E '' H)
      rw [← E.image_frontier]
      exact mem_image_of_mem _ hz
    rw [show C.point p = B.surface.project (C.coordinate • z) from C.point_projection z hzCore]
    exact mem_image_of_mem _ hImage
  change projection Γ z ∉ downstairsCut Γ (fun _ : Fin 1 => a)
  intro hCut
  have hTrace : projection Γ z ∈ projection Γ '' range a.axis := by
    simpa only [downstairsCut,pslAxisTrace,iUnion_const] using hCut
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hTrace
  have ht' : markedAxisCorePoint a t = p := Subtype.ext ht
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hLine := (C.marked_axis_class_length_trace B.curves a).2
  rw [hClass] at hLine
  have hCutPt : C.point p ∈ B.curves.trace γ := by
    rw [hLine,←ht']
    exact mem_image_of_mem _ (mem_range_self t)
  exact Set.disjoint_left.mp (intrinsic_interior_disjoint_boundary B) (hInt hCutPt) hBd

/-- An actual axial generator whose whole axis avoids the cut belongs to
exactly one downstairs side, detected by conjugacy into the actual stabilizer. -/
theorem axial_shore_iff_conjugate_stabilizer (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)
    (hs : IsSimpleCut Γ cut) (b : Deck Γ) (hPrim : IsPrimitiveDeck Γ b)
    (hAx : IsAxial (b : PSL2))
    (hAvoid : axisSet (b : PSL2) ⊆ cutOpen Γ cut)
    (x : ℍ) (hx : x ∈ axisSet (b : PSL2)) (c : Vertex Γ cut) :
    let r : Vertex Γ cut := ConnectedComponents.mk ⟨x,hAvoid hx⟩
    downstairsComponent Γ cut r = downstairsComponent Γ cut c ↔
      ∃ g : Deck Γ, g * b * g⁻¹ ∈ componentStabilizer Γ cut c := by
  dsimp only
  let r : Vertex Γ cut := ConnectedComponents.mk ⟨x,hAvoid hx⟩
  have hLine : ∃ f : ℝ → ℍ, Isometry f ∧ range f = axisSet (b : PSL2) := by
    obtain ⟨f,hf,L,hL,hTrans⟩ := hAx
    exact ⟨f,hf,(axisSet_eq_range _ f hf L hL hTrans).symm⟩
  have hPre : IsPreconnected (axisSet (b : PSL2)) := by
    obtain ⟨f,hf,hEq⟩ := hLine
    rw [← hEq]
    exact isPreconnected_range hf.continuous
  have hPart : axisSet (b : PSL2) ⊆ componentRegion Γ cut r := by
    rw [componentRegion_eq_componentIn Γ cut r ⟨x,hAvoid hx⟩ rfl]
    exact hPre.subset_connectedComponentIn hx hAvoid
  have hBx : (b : PSL2) • x ∈ axisSet (b : PSL2) := by
    obtain ⟨f,hf,L,hL,hTrans⟩ := hAx
    rw [axisSet_eq_range _ f hf L hL hTrans] at hx ⊢
    obtain ⟨s,rfl⟩ := hx
    exact ⟨s+L,(hTrans s).symm⟩
  have hFix := mem_componentStabilizer_of_point Γ cut r b x (hPart hx) (hPart hBx)
  rw [CutTree.Classical.downstairs_component_orbit Γ cut hs]
  apply exists_congr
  intro g
  constructor
  · intro he
    change g • r = c at he
    change (g * b * g⁻¹) • c = c
    change b • r = r at hFix
    rw [←he]
    simp only [mul_smul,inv_smul_smul,hFix]
  · intro hg
    let a := g * b * g⁻¹
    let d := componentAction Γ cut g r
    have hFixD : a ∈ componentStabilizer Γ cut d := by
      change (g * b * g⁻¹) • (g • r) = g • r
      change b • r = r at hFix
      simp only [mul_smul,inv_smul_smul,hFix]
    change d = c
    by_contra hne
    obtain ⟨hTree,hAdj,_,hEdge,_⟩ := CutTree.Classical.dual_cut_tree Γ cut hs
    obtain ⟨v,hNear,hFixed⟩ := first_neighbor_fixed _ hTree d c hne
    have hFixV := hFixed (actionGraphIso _ _ a hAdj) hFixD hg
    obtain ⟨i,j,hRead⟩ := hEdge d v hNear
    have hEdgeFix : a ∈ edgeStabilizer Γ cut d v := ⟨hFixD,hFixV⟩
    rw [hRead] at hEdgeFix
    let w := j * (cut i).deck * j⁻¹
    have hPow : (a : PSL2) ∈ Subgroup.zpowers (w : PSL2) := by
      obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hEdgeFix
      exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun x : Deck Γ => (x : PSL2)) hn⟩
    have haPrim := (native_primitive_iff_psl Γ a).mp (primitive_map (MulAut.conj g) b hPrim)
    have hLineA : axisSet (a : PSL2) = axisSet (w : PSL2) := by
      rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ w.property haPrim hPow with he | he
      · rw [he]
      · rw [he,axisSet_inv]
    have hAxis : (g : PSL2) • x ∈ axisSet (a : PSL2) := by
      change (g : PSL2) • x ∈ axisSet ((g : PSL2) * (b : PSL2) * (g : PSL2)⁻¹)
      rw [axisSet_conjugate]
      exact mem_image_of_mem _ hx
    rw [hLineA] at hAxis
    change (g : PSL2) • x ∈ axisSet ((j : PSL2) * ((cut i).deck : PSL2) * (j : PSL2)⁻¹) at hAxis
    rw [axisSet_conjugate,axisSet_eq_range _ _ (cut i).isometry _ (cut i).period_pos (cut i).translates] at hAxis
    obtain ⟨z,hz,hr⟩ := hAxis
    have hCut : projection Γ ((g : PSL2) • x) ∈ pslAxisTrace Γ (cut i) := by
      refine ⟨z,hz,?_⟩
      rw [←hr]
      exact (projection_smul Γ j z).symm
    have hOpen : projection Γ ((g : PSL2) • x) ∉ downstairsCut Γ cut :=
      (cutOpen_deck Γ cut g x).mpr (hAvoid hx)
    exact hOpen (mem_iUnion.mpr ⟨i,hCut⟩)

/-- In the same reference region, the original positive cuff belongs to a
shore precisely when one conjugate of its original peripheral word preserves
that region. The ordinary cusp labels use the same marking and region. -/
theorem reference_cut_split_with_positive_cuff
    {R : CofiniteSurfaceGroup} {k b : ℕ} {P : PeripheralSystem R.val (k+b)}
    {L : Fin b → ℝ} (hL : ∀ i, 0 < L i)
    (ρ : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths k L))
    {B : BorderedGeometry.{u,v}} (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B)
    (i : Fin b)
    (y : ℍ) (hy : y ∈ cutOpen (BorderedWP.markedImage ρ)
      (fun _ : Fin 1 => C.markedAxisEquiv.symm (B.curves.representative γ))) :
    let Γ := BorderedWP.markedImage ρ
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let cut : Fin 1 → PSLAxis Γ := fun _ => a
    let c : Vertex Γ cut := ConnectedComponents.mk ⟨y,hy⟩
    let P₀ := markedCuspPeripherals hL ρ
    let q := P.generator (Fin.natAdd k i)
    ∃ (x : ℍ) (hx : x ∈ cutOpen Γ cut) (f : ℍ ≃ₜ ℍ),
      x ∈ axisSet (ρ.val.hom q) ∧
      (∀ d : Deck R.val, ∀ z : ℍ, f (d • z) = markedReferenceDeckEquiv ρ d • f z) ∧
      f '' referenceLoopRegion (R:=R.val) f a.axis y = componentRegion Γ cut c ∧
      (∀ j : Fin k, downstairsComponent Γ cut (cuspVertex Γ cut P₀ j) = downstairsComponent Γ cut c ↔
        ∃ d : Deck R.val,
          (fun z : ℍ => (d * P.generator (Fin.castAdd b j) * d⁻¹ : Deck R.val) • z) ''
            referenceLoopRegion (R:=R.val) f a.axis y = referenceLoopRegion (R:=R.val) f a.axis y) ∧
      (downstairsComponent Γ cut (ConnectedComponents.mk ⟨x,hx⟩) = downstairsComponent Γ cut c ↔
        ∃ d : Deck R.val, (fun z : ℍ => (d * q * d⁻¹ : Deck R.val) • z) ''
          referenceLoopRegion (R:=R.val) f a.axis y = referenceLoopRegion (R:=R.val) f a.axis y) := by
  dsimp only
  let Γ := BorderedWP.markedImage ρ
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let c : Vertex Γ cut := ConnectedComponents.mk ⟨y,hy⟩
  let q := P.generator (Fin.natAdd k i)
  let e := markedReferenceDeckEquiv ρ
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  have hPeriod := (C.marked_axis_class_length_trace B.curves a).1
  rw [hClass] at hPeriod
  have hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period) := by
    have hNative := (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
    rw [show B.curves.length γ = a.period from hPeriod] at hNative
    intro s hs' t ht' he
    exact hNative hs' ht' (Subtype.ext he)
  have hCut : IsSimpleCut Γ cut :=
    ⟨fun _ => hSimple,fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have hLen : 0 < carrierBoundaryLengths k L (Fin.natAdd k i) := by
    simpa only [carrierBoundaryLengths,Fin.append_right] using hL i
  have hPrim : IsPrimitiveDeck Γ (e q) := by
    have hOrig : IsPrimitiveDeck R.val q := P.primitive (Fin.natAdd k i)
    refine ⟨fun h => hOrig.1 (e.injective (h.trans e.map_one.symm)),?_⟩
    intro w m hm he
    apply hOrig.2 (e.symm w) m hm
    simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg e.symm he
  have hAx : IsAxial (e q : PSL2) := ρ.property.boundary_axial _ hLen
  have hAvoid : axisSet (e q : PSL2) ⊆ cutOpen Γ cut :=
    (ρ.property.boundary_frontier _ hLen).trans (marked_frontier_in_singletonCutOpen C γ hInt)
  obtain ⟨f,hMark,hV,hCusp⟩ := reference_cut_split_of_marking hL ρ a hSimple y hy
  let V := referenceLoopRegion (R:=R.val) f a.axis y
  obtain ⟨x,hx⟩ : (axisSet (e q : PSL2)).Nonempty := by
    obtain ⟨u,hu,T,hT,htr⟩ := hAx
    rw [axisSet_eq_range _ u hu T hT htr]
    exact range_nonempty _
  refine ⟨x,hAvoid hx,f,hx,hMark,hV,hCusp,?_⟩
  have hEquiv := axial_shore_iff_conjugate_stabilizer Γ cut hCut (e q) hPrim hAx hAvoid x hx c
  dsimp only at hEquiv
  refine hEquiv.trans ?_
  have hImage (g : Deck R.val) :
      f '' ((fun z : ℍ => g • z) '' V) =
        (fun z : ℍ => (e g : PSL2) • z) '' componentRegion Γ cut c := by
    rw [←hV,image_image,image_image]
    exact congrArg (fun g : ℍ → ℍ => g '' V) (funext (hMark g))
  constructor
  · rintro ⟨d,hd⟩
    obtain ⟨d,rfl⟩ := e.surjective d
    refine ⟨d,Set.image_injective.mpr f.injective ?_⟩
    rw [hImage,hV,map_mul,map_mul,map_inv]
    exact (mem_componentStabilizer_iff_region Γ cut c _).mp hd
  · rintro ⟨d,hd⟩
    refine ⟨e d,(mem_componentStabilizer_iff_region Γ cut c _).mpr ?_⟩
    rw [←show e (d * q * d⁻¹) = e d * e q * (e d)⁻¹ by rw [map_mul,map_mul,map_inv]]
    rw [←hImage (d * q * d⁻¹),hd,hV]

end WP.V5.Local.BorderedSource
