import Papers.WP.Proof.External.ArbitraryQuotientNullJordanDisk
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutExteriorPaths
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalPerimeter
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInitialNullPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReturnJordanCap
import Mathlib.Order.Preorder.Finite

/-! Maximal physical null carriers separate the original null curves
into compact blocks that can be placed simultaneously. -/

noncomputable section
set_option autoImplicit false

open Function Metric Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.OrdinaryNullJordan

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def projectedCompactHomeomorph (K : Set ℍ)
    (hK : IsCompact K) (hInj : InjOn (OrbitSurface.projection Γ) K) :
    K ≃ₜ OrbitSurface.projection Γ '' K := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let p (x : K) := OrbitSurface.projection Γ x.val
  have hp : Continuous p := (OrbitSurface.continuous_projection Γ).comp continuous_subtype_val
  have hi : Function.Injective p := fun x y h => Subtype.ext (hInj x.property y.property h)
  have hRange : range p = OrbitSurface.projection Γ '' K := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  exact (hp.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)

omit [IsCancelSMul Γ ℍ] in
private theorem exists_closed_lift_in_projected_compact (K : Set ℍ)
    (hK : IsCompact K) (hInj : InjOn (OrbitSurface.projection Γ) K)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.trace ⊆ OrbitSurface.projection Γ '' K) :
    ∃ G : ClosedLoop ℍ, (∀ t, OrbitSurface.projection Γ (G.map t) = f.map t) ∧
      ∀ t, G.map t ∈ K := by
  let e := projectedCompactHomeomorph K hK hInj
  let q (t : unitInterval) : OrbitSurface.projection Γ '' K := ⟨f.map t, hf (mem_range_self t)⟩
  have hq : Continuous q := f.map.continuous.subtype_mk _
  let G : ClosedLoop ℍ := ⟨⟨fun t => (e.symm (q t)).val,
    continuous_subtype_val.comp (e.symm.continuous.comp hq)⟩,
    congrArg (fun y : OrbitSurface.projection Γ '' K => (e.symm y).val) (Subtype.ext f.closed)⟩
  refine ⟨G, ?_, fun t => (e.symm (q t)).property⟩
  intro t
  exact congrArg Subtype.val (e.apply_symm_apply (q t))

omit [IsCancelSMul Γ ℍ] in
private theorem simplyConnected_projected_jordan_carrier (e : ℂ ≃ₜ ℍ)
    (hInj : InjOn (OrbitSurface.projection Γ) (e '' closedBall (0 : ℂ) 1)) :
    IsSimplyConnected (OrbitSurface.projection Γ '' (e '' closedBall (0 : ℂ) 1)) := by
  let K := e '' closedBall (0 : ℂ) 1
  have hK : IsCompact K := (isCompact_closedBall _ _).image e.continuous
  let : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  have hDisk : IsSimplyConnected (closedBall (0 : ℂ) 1) := by
    change SimplyConnectedSpace (closedBall (0 : ℂ) 1)
    infer_instance
  let : SimplyConnectedSpace K := (e.isSimplyConnected_image.mpr hDisk).simplyConnectedSpace
  exact (projectedCompactHomeomorph K hK hInj).symm.toHomotopyEquiv.simplyConnectedSpace

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "G" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection G
local notation "NullIndex(" f ")" => {i // basedClass (f i) = 1}

include hz in
/-- The original finite null interface moves into disjoint small
physical disks inside the cut. Every non-null original contour stays
fixed, and each transported null contour retains its original lifted
parameter in the chart of its encompassing maximal null block. The
closed support of every chart contraction avoids all original non-null contours. -/
theorem exists_initial_actual_null_block_placement_avoiding_essential {n : ℕ}
    (f : Fin n → ClosedLoop (OrbitSurface G)) (hSimple : ∀ i, (f i).Simple)
    (hInside : ∀ i, (f i).trace ⊆ interior (imageDomain G C))
    (hDisj : Pairwise fun i j => Disjoint (f i).trace (f j).trace) :
    ∃ (A : CompactCutIsotopy G C) (M : Finset (NullIndex(f)))
      (block : NullIndex(f) → M) (center : M → ℍ) (radius chartRadius : M → ℝ),
      (∀ j, 0 < radius j ∧ radius j < chartRadius j ∧ radius j < (center j).im) ∧
      (∀ j, InjOn π ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ)) ∧
      (∀ j, π '' ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ) ⊆
        interior (imageDomain G C)) ∧
      Pairwise (Disjoint on fun j : M => π '' ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ)) ∧
      (∀ j i, basedClass (f i) ≠ 1 →
        Disjoint (π '' ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ)) (f i).trace) ∧
      (∀ i, basedClass (f i) ≠ 1 → ∀ t x, x ∈ (f i).trace → A.map t x = x) ∧
      ∀ i : NullIndex(f), ∃ L : ClosedLoop ℍ, (∀ s, π (L.map s) = (f i).map s) ∧
        ∀ s, (A.coverLift (1, L.map s) : ℂ) ∈ ball (center (block i) : ℂ) (radius (block i)) := by
  classical
  let N := NullIndex(f)
  have hCarrier (i : N) : ∃ e : ℂ ≃ₜ ℍ,
      InjOn π (e '' closedBall (0 : ℂ) 1) ∧
      frontier (π '' (e '' closedBall (0 : ℂ) 1)) = (f i).trace := by
    obtain ⟨_, e, _, _, hInj, hFront⟩ :=
      exists_projected_jordan_carrier_of_null_simple (f i) (hSimple i) i.property
    exact ⟨e, hInj, hFront⟩
  choose e hInj hFront using hCarrier
  let U (i : N) : Set ℍ := e i '' closedBall (0 : ℂ) 1
  let K (i : N) := π '' U i
  have hU (i : N) : IsCompact (U i) := (isCompact_closedBall _ _).image (e i).continuous
  have hK (i : N) : IsCompact (K i) := (hU i).image (OrbitSurface.continuous_projection G)
  have hKInside (i : N) : K i ⊆ interior (imageDomain G C) :=
    compact_carrier_subset_cut_interior Δ F z hz _ (hK i) ((hFront i).symm ▸ hInside i)
  have hTrace (i : N) : (f i).trace ⊆ K i :=
    (hFront i).symm ▸ (frontier_subset_closure.trans (hK i).isClosed.closure_eq.subset)
  let M : Finset N := Finset.univ.filter fun i => Maximal (· ∈ range K) (K i)
  have hMax (i : M) : Maximal (· ∈ range K) (K i.val) := (Finset.mem_filter.mp i.property).2
  have hBlock : ∀ i : N, ∃ j : M, K i ⊆ K j.val := by
    intro i
    obtain ⟨B, hIB, hB⟩ := (finite_range K).exists_le_maximal (mem_range_self i)
    obtain ⟨j, rfl⟩ := hB.1
    exact ⟨⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩, hIB⟩
  choose block hSubBlock using hBlock
  have hPair : Pairwise (Disjoint on fun i : M => K i.val) := by
    intro i j hij
    have hij' : (i.val.val : Fin n) ≠ j.val.val := fun he => hij (Subtype.ext (Subtype.ext he))
    have hSep := hDisj hij'
    have hNe : K i.val ≠ K j.val := by
      intro he
      have hSame := (hFront i.val).symm.trans ((congrArg frontier he).trans (hFront j.val))
      exact disjoint_left.mp hSep (mem_range_self 0) (hSame ▸ mem_range_self 0)
    rcases projected_jordan_carriers_disjoint_or_nested (e i.val) (e j.val) (hInj i.val)
      (hInj j.val) (by rw [hFront i.val, hFront j.val]; exact hSep) with h | h | h
    · exact h
    · have hLe : K i.val ⊆ K j.val := h.trans interior_subset
      exact (hNe (Subset.antisymm hLe ((hMax i).2 (mem_range_self j.val) hLe))).elim
    · have hLe : K j.val ⊆ K i.val := h.trans interior_subset
      exact (hNe (Subset.antisymm ((hMax j).2 (mem_range_self i.val) hLe) hLe)).elim
  let P := ⋃ i : {i // basedClass (f i) ≠ 1}, (f i).trace
  have hP : IsClosed P := (isCompact_iUnion fun i : {i // basedClass (f i) ≠ 1} =>
    isCompact_range (f i).map.continuous).isClosed
  have hFix : ∀ i : M, Disjoint (K i.val) P := by
    intro i
    rw [disjoint_iUnion_right]
    intro j
    have hji : j.val ≠ i.val.val := fun he => j.property (he.symm ▸ i.val.property)
    exact (disjoint_essential_trace_of_disjoint_simplyConnected_frontier (hK i.val).isClosed
      (simplyConnected_projected_jordan_carrier (e i.val) (hInj i.val))
      (f j) j.property (by rw [hFront i.val]; exact hDisj hji)).symm
  obtain ⟨δ, hδ, hThick⟩ := exists_pairwise_disjoint_chart_thickenings
    (fun i : M => K i.val) (fun i => hK i.val) hPair
  let O (i : M) := thickening (δ i) (K i.val) ∩ (interior (imageDomain G C) \ P)
  have hO (i : M) : IsOpen (O i) := isOpen_thickening.inter (isOpen_interior.sdiff hP)
  have hOInside (i : M) : O i ⊆ interior (imageDomain G C) := fun _ h => h.2.1
  have hKO (i : M) : K i.val ⊆ O i := fun x hx =>
    ⟨self_subset_thickening (hδ i) _ hx, hKInside i.val hx, fun hp => disjoint_left.mp (hFix i) hx hp⟩
  have hODisj : Pairwise (Disjoint on O) := fun i j hij =>
    (hThick hij).mono inter_subset_left inter_subset_left
  obtain ⟨A, center, radius, chartRadius, hA, hPlacement⟩ :=
    exists_joint_initial_charted_null_block_motion (fun i : M => e i.val) O hO hOInside hODisj
      (fun i => hInj i.val) hKO
  refine ⟨A, M, block, center, radius, chartRadius, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hR, hRChart, hHeight, _⟩ := hPlacement i
    exact ⟨hR, hRChart, hHeight⟩
  · exact fun i => (hPlacement i).2.2.2.1
  · exact fun i => (hPlacement i).2.2.2.2.1.trans (hOInside i)
  · exact fun i j hij => (hODisj hij).mono (hPlacement i).2.2.2.2.1 (hPlacement j).2.2.2.2.1
  · intro j i hi
    exact disjoint_left.mpr fun x hx hi' =>
      ((hPlacement j).2.2.2.2.1 hx).2.2 (mem_iUnion_of_mem ⟨i,hi⟩ hi')
  · intro i hi t x hx
    exact hA t x (fun j h => h.2.2 (mem_iUnion_of_mem ⟨i, hi⟩ hx))
  · intro i
    have hIn : (f i).trace ⊆ K (block i).val := (hTrace i).trans (hSubBlock i)
    obtain ⟨L, hL, hRange⟩ := exists_closed_lift_in_projected_compact _ (hU (block i).val)
      (hInj (block i).val) (f i) hIn
    exact ⟨L, hL, fun s => (hPlacement (block i)).2.2.2.2.2.2 _ (hRange s)⟩

include hz in
/-- The original finite null interface moves into disjoint small
physical disks inside the cut. Every non-null original contour stays
fixed, and each transported null contour retains its original lifted
parameter in the chart of its encompassing maximal null block. -/
theorem exists_initial_actual_null_block_placement {n : ℕ}
    (f : Fin n → ClosedLoop (OrbitSurface G)) (hSimple : ∀ i, (f i).Simple)
    (hInside : ∀ i, (f i).trace ⊆ interior (imageDomain G C))
    (hDisj : Pairwise fun i j => Disjoint (f i).trace (f j).trace) :
    ∃ (A : CompactCutIsotopy G C) (M : Finset (NullIndex(f)))
      (block : NullIndex(f) → M) (center : M → ℍ) (radius chartRadius : M → ℝ),
      (∀ j, 0 < radius j ∧ radius j < chartRadius j ∧ radius j < (center j).im) ∧
      (∀ j, InjOn π ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ)) ∧
      (∀ j, π '' ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ) ⊆
        interior (imageDomain G C)) ∧
      Pairwise (Disjoint on fun j : M => π '' ((↑) ⁻¹' ball (center j : ℂ) (chartRadius j) : Set ℍ)) ∧
      (∀ i, basedClass (f i) ≠ 1 → ∀ t x, x ∈ (f i).trace → A.map t x = x) ∧
      ∀ i : NullIndex(f), ∃ L : ClosedLoop ℍ, (∀ s, π (L.map s) = (f i).map s) ∧
        ∀ s, (A.coverLift (1, L.map s) : ℂ) ∈ ball (center (block i) : ℂ) (radius (block i)) := by
  obtain ⟨A,M,block,center,radius,chartRadius,hRadius,hChart,hInside,hDis,_,hFixed,hLift⟩ :=
    exists_initial_actual_null_block_placement_avoiding_essential Δ F z hz f hSimple hInside hDisj
  exact ⟨A,M,block,center,radius,chartRadius,hRadius,hChart,hInside,hDis,hFixed,hLift⟩

end WP.Spectral.RelativeGeodesic
