import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ReturningArcDiskExclusion

/-! A consecutive actual projected crossing arc has exact signed physical
boundary endpoints in one lift-rooted cut piece. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial FiniteCut.MarkedCut
open WP.External.HyperbolicPacking

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "π" => OrbitSurface.projection Δ

/-- An actual consecutive crossing arc lies in one open cut component,
and either contact point is in its literal lifted frontier. -/
theorem actual_consecutive_geodesic_arc_cut_frontier
    (a : ℝ → ℍ) (ha : Isometry a) (s t : ℝ) (hst : s < t)
    (hInterior : ∀ u ∈ Ioo s t, π (a u) ∉ cutTrace Δ F)
    (hStart : π (a s) ∈ cutTrace Δ F) (hEnd : π (a t) ∈ cutTrace Δ F) :
    let z := a ((s+t)/2)
    z ∈ cutOpen Δ F ∧ a '' Ioo s t ⊆ cutComponent Δ F z ∧
      a s ∈ frontier (pieceDomain Δ F z) ∧ a t ∈ frontier (pieceDomain Δ F z) := by
  let z := a ((s+t)/2)
  have hzT : (s+t)/2 ∈ Ioo s t := ⟨by linarith, by linarith⟩
  have hU : a '' Ioo s t ⊆ cutOpen Δ F := by
    rintro _ ⟨u,hu,rfl⟩
    exact hInterior u hu
  have hz : z ∈ cutOpen Δ F := hInterior _ hzT
  have hPre : IsPreconnected (a '' Ioo s t) :=
    isPreconnected_Ioo.image _ ha.continuous.continuousOn
  have hArc : a '' Ioo s t ⊆ cutComponent Δ F z :=
    hPre.subset_connectedComponentIn (mem_image_of_mem _ hzT) hU
  have hClosure : a '' Icc s t ⊆ pieceDomain Δ F z := by
    rw [← closure_Ioo hst.ne]
    exact (image_closure_subset_closure_image ha.continuous).trans (closure_mono hArc)
  have hFront (u : ℝ) (hu : u ∈ Icc s t) (hCuff : π (a u) ∈ cutTrace Δ F) :
      a u ∈ frontier (pieceDomain Δ F z) := by
    rw [frontier, (pieceDomain_closed Δ F z).closure_eq]
    refine ⟨hClosure (mem_image_of_mem _ hu), ?_⟩
    intro hInt
    rw [pieceDomain_interior_eq_component Δ F z hz] at hInt
    exact (cutComponent_subset Δ F z hInt) hCuff
  exact ⟨hz, hArc, hFront s ⟨le_rfl,hst.le⟩ hStart, hFront t ⟨hst.le,le_rfl⟩ hEnd⟩

variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "K" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "q" =>
  boundaryProjection K C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)

/-- Read the exact original signed shore at a frontier endpoint, using
the original physical cuff class at its projection. -/
theorem actual_projected_geodesic_arc_endpoint_named_shore
    (x : ℍ) (hx : x ∈ frontier C) (c : Classes.Primitive Δ) (hc : c ∈ F)
    (hOld : π x ∈ Classes.trace Δ c) :
    ∃ I : BoundaryCutLift Δ F z, I.val.1 = ⟨c,hc⟩ ∧
      x ∈ axisLift Δ c I.val.2 ∧
      boundaryCutLiftComponent Δ F z I = ConnectedComponents.mk (q ⟨x,hx⟩) ∧
      (finiteCutSideEmbedding Δ F hs hd z hz (ConnectedComponents.mk (q ⟨x,hx⟩))).1 = ⟨c,hc⟩ := by
  obtain ⟨y, hy, he⟩ := hOld
  obtain ⟨d, hd'⟩ := (OrbitSurface.projection_eq_iff Δ y x).mp he
  have hLift : x ∈ axisLift Δ c d := ⟨y, hy, hd'⟩
  let I : BoundaryCutLift Δ F z := ⟨(⟨c,hc⟩, d),
    cut_lift_whole_frontier Δ F hs hd z hz c hc d x hLift hx⟩
  let A := liftFrame Δ c d
  have hA : range (conjugateAxis A) ⊆ frontier C := by
    rw [← axisLift_eq_normalized]
    exact I.property
  have hX : x ∈ range (conjugateAxis A) := (axisLift_eq_normalized Δ c d) ▸ hLift
  have hMem : q ⟨x,hx⟩ ∈ boundaryLineTrace K C (pieceDomain_invariant Δ F z)
      (pieceDomain_closed Δ F z) A := ⟨⟨x,hx⟩, hX, rfl⟩
  have hTrace := boundaryLineTrace_eq_component K C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    A hA (boundaryCutLiftPoint Δ F z I) (boundaryCutLiftPoint_mem_trace Δ F z I)
  have hComp : boundaryCutLiftComponent Δ F z I = ConnectedComponents.mk (q ⟨x,hx⟩) := by
    have hConn : q ⟨x,hx⟩ ∈ connectedComponent (boundaryCutLiftPoint Δ F z I) := hTrace ▸ hMem
    exact ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq hConn)
  refine ⟨I,rfl,hLift,hComp,?_⟩
  rw [← hComp]
  exact congrArg Prod.fst (catalog_signature Δ F hs hd z hz I)

end WP.Geometry.HyperbolicModel.FiniteCut
