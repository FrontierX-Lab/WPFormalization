import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.BoundaryCycleRealization
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.BoundaryCircleOpenness
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.SubsurfaceBoundaryArcCover

/-! Every point of the actual compact regular frontier belongs to a genuine cuff. -/

noncomputable section

open Set Topology
open scoped Graph

namespace WP.V5.Stage1.FGCore

open WP.External.ShortLoopStraighteningGeometry

/-- A connected component inherits any chart arc that meets it and is
therefore covered by a finite family of literal open interval charts. -/
private theorem component_finite_interval_cover {X ι : Type} [TopologicalSpace X] [Finite ι]
    (a : ι → C(unitInterval, X)) (ha : ∀ i, Function.Injective (a i))
    (hOpen : ∀ i, IsOpen (a i '' Ioo (0 : unitInterval) 1))
    (hCover : ⋃ i, a i '' Ioo (0 : unitInterval) 1 = univ) (q : X) :
    ∃ (κ : Type) (_ : Finite κ) (b : κ → C(unitInterval,connectedComponent q)),
      (∀ i, Function.Injective (b i) ∧ IsOpen (b i '' Ioo (0 : unitInterval) 1)) ∧
      ⋃ i, b i '' Ioo (0 : unitInterval) 1 = univ := by
  let Cq := connectedComponent q
  let κ := {i : ι // range (a i) ⊆ Cq}
  let b (i : κ) : C(unitInterval,Cq) := ⟨fun t => ⟨a i.val t,i.property (mem_range_self t)⟩,
    (a i.val).continuous.subtype_mk _⟩
  have hIm (i : κ) : b i '' Ioo (0 : unitInterval) 1 =
      (Subtype.val : Cq → X) ⁻¹' (a i.val '' Ioo (0 : unitInterval) 1) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,he⟩
      exact ⟨t,ht,Subtype.ext he⟩
  refine ⟨κ,inferInstance,b,fun i => ⟨fun _ _ he => ha i.val (congrArg Subtype.val he),?_⟩,?_⟩
  · rw [hIm]
    exact (hOpen i.val).preimage continuous_subtype_val
  · apply eq_univ_of_forall
    intro x
    have hx : x.val ∈ ⋃ i, a i '' Ioo (0 : unitInterval) 1 := hCover.symm ▸ mem_univ _
    obtain ⟨i,t,ht,he⟩ := mem_iUnion.mp hx
    have hArc : IsPreconnected (range (a i)) := isPreconnected_range (a i).continuous
    have hSub : range (a i) ⊆ Cq := by
      change range (a i) ⊆ connectedComponent q
      rw [connectedComponent_eq x.property]
      exact hArc.subset_connectedComponent ⟨t,he⟩
    exact mem_iUnion.mpr ⟨⟨i,hSub⟩,t,ht,Subtype.ext he⟩

private theorem whole_component_is_simple_loop {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (ι : Type) [Finite ι]
    (a : ι → C(unitInterval, X)) (ha : ∀ i, Function.Injective (a i))
    (hOpen : ∀ i, IsOpen (a i '' Ioo (0 : unitInterval) 1))
    (hCover : ⋃ i, a i '' Ioo (0 : unitInterval) 1 = univ) :
    ∃ f : ClosedLoop X, f.Simple ∧ f.trace = univ := by
  have hCharts (x : X) : ∃ u : C(unitInterval, X), Function.Injective u ∧
      IsOpen (u '' Ioo (0 : unitInterval) 1) ∧ x ∈ u '' Ioo (0 : unitInterval) 1 := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover.symm ▸ mem_univ x)
    exact ⟨a i,ha i,hOpen i,hi⟩
  obtain ⟨V,J,hV,hJ,d,hCarrier,hEdge⟩ := finite_interval_cover_has_native_graph a ha hOpen hCover
  let : Finite V := hV
  let : Finite J := hJ
  obtain ⟨e,he⟩ := finite_boundary_graph_contains_cycle d hCarrier hEdge
    (fun x => ⟨(hCharts x).choose,(hCharts x).choose_spec.1,(hCharts x).choose_spec.2.2⟩)
  obtain ⟨f,hf⟩ := actual_boundary_cycle_realizes_simple_loop d hEdge he
  have hOp : IsOpen f.trace := simple_loop_trace_isOpen_of_interval_neighborhoods f hf hCharts
  have hCl : IsClosed f.trace := (isCompact_range f.map.continuous).isClosed
  have hNon : f.trace.Nonempty := ⟨f.map 0,mem_range_self 0⟩
  exact ⟨f,hf,(IsClopen.eq_univ ⟨hCl,hOp⟩ hNon)⟩

/-- Each point of the original physical boundary lies on a genuine simple
closed loop contained in that boundary. The connected component is covered
by a finite graph cycle whose image is closed and open in the component. -/
theorem actual_compact_regular_frontier_has_simple_cuffs {X : Type} [TopologicalSpace X]
    [T2Space X] (K : Set X) (hK : IsCompact K)
    (hCharts : ∀ q ∈ frontier K, ∃ e : OpenPartialHomeomorph X ℂ,
      q ∈ e.source ∧ e q = 0 ∧ ∀ y ∈ e.source, y ∈ K ↔ 0 ≤ (e y).im) :
    ∀ q ∈ frontier K, ∃ f : ClosedLoop X, f.Simple ∧ q ∈ f.trace ∧ f.trace ⊆ frontier K := by
  intro q hq
  obtain ⟨ι,hι,a,ha,hCov⟩ := finite_embedded_arc_cover_of_compact_halfplane_charts K hK hCharts
  let : Finite ι := hι
  let Q : frontier K := ⟨q,hq⟩
  let Cq := connectedComponent Q
  let : ConnectedSpace Cq := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨κ,hκ,b,hb,hCover⟩ := component_finite_interval_cover a
    (fun i => (ha i).1) (fun i => (ha i).2) hCov Q
  let : Finite κ := hκ
  obtain ⟨f,hf,hAll⟩ := whole_component_is_simple_loop κ b
    (fun i => (hb i).1) (fun i => (hb i).2) hCover
  let F : C(Cq,X) := ⟨fun x => x.val.val,continuous_subtype_val.comp continuous_subtype_val⟩
  have hF : Function.Injective F := Subtype.val_injective.comp Subtype.val_injective
  let g : ClosedLoop X := ⟨F.comp f.map,congrArg F f.closed⟩
  have hg : g.Simple := fun s hs t ht he => hf hs ht (hF he)
  let w : Cq := ⟨Q,mem_connectedComponent⟩
  have hw : w ∈ f.trace := hAll.symm ▸ mem_univ w
  obtain ⟨t,ht⟩ := hw
  refine ⟨g,hg,⟨t,congrArg F ht⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact (f.map s).val.property

end WP.V5.Stage1.FGCore
