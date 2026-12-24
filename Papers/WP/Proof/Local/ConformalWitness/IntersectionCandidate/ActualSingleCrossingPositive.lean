import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.JordanCrossingParity
import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.ActualPeripheral

/-! A genuine transverse intersection rules out each actual disk or cusp
region and supplies positive homotopy length on the original quotient. -/

noncomputable section
set_option autoImplicit false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.V5.Local.ConformalWitness.LoopSeparation
open WP.Geometry.HyperbolicModel

/-- Interchange the two original transverse coordinate axes. -/
theorem crossAt_swap {X : Type*} [TopologicalSpace X] {C D : Set X} {p : X}
    (h : CrossAt C D p) : CrossAt D C p := by
  obtain ⟨e, hp, h0, hRead⟩ := h
  let s := (Homeomorph.prodComm ℝ ℝ).toOpenPartialHomeomorph
  let E := e.trans s
  refine ⟨E, ?_, ?_, fun w hw => ?_⟩
  · change p ∈ e.source ∧ e p ∈ s.source
    exact ⟨hp, mem_univ _⟩
  · change Prod.swap (e p) = (0, 0)
    rw [h0]
    rfl
  · change w ∈ e.source ∧ e w ∈ s.source at hw
    exact ⟨(hRead w hw.1).2, (hRead w hw.1).1⟩

private theorem no_crossing_of_regular_closed_frontier {X : Type} [MetricSpace X]
    (f g : ClosedLoop X) (hg : g.Simple) (hCross : SingleCrossing f g)
    (K : Set X) (hK : IsClosed K) (hBoundary : frontier K = f.trace)
    (hInner : frontier K ⊆ closure (interior K)) : False := by
  obtain ⟨p, hMeet, hAt⟩ := hCross
  have hBoth : p ∈ f.trace ∩ g.trace := hMeet.symm ▸ mem_singleton p
  have hp : p ∈ frontier K := hBoundary.symm ▸ hBoth.1
  apply no_single_crossing_of_jordan_sides f g hg hMeet isOpen_interior hK.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) ?_ (hInner hp) ?_ hAt
  · rw [← hBoundary, compl_frontier_eq_union_interior, hK.isOpen_compl.interior_eq]
  · rw [closure_compl]
    exact hp.2

private theorem disk_boundary_approached_by_interior {X : Type*} [MetricSpace X]
    {f : ClosedLoop X} (D : DiskBoundedBy f) :
    frontier (range D.map) ⊆ closure (interior (range D.map)) := by
  intro p hp
  rw [D.frontier_eq, ← circleMap_range_eq_trace] at hp
  obtain ⟨s, rfl⟩ := hp
  let q : ClosedDisk := ⟨(D.circle s).val, le_of_eq (D.circle s).property⟩
  let U : Set ClosedDisk := {z | dist z.val 0 < 1}
  have hU : Subtype.val '' U = ball (0 : ℂ) 1 := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro hw
      exact ⟨⟨w, (mem_ball.mp hw).le⟩, hw, rfl⟩
  have hq : q ∈ closure U := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hU,
      closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact q.property
  have hMap : D.map q = f.circleMap s := D.boundary s
  rw [← hMap]
  exact closure_mono (D.inner_open.subset_interior_iff.mpr (image_subset_range _ _))
    (mem_closure_image D.map.continuous.continuousAt hq)

private theorem cusp_boundary_approached_by_interior {X : Type*} [MetricSpace X]
    {f : ClosedLoop X} (D : CuspEndBoundedBy f) :
    frontier (range D.map) ⊆ closure (interior (range D.map)) := by
  intro p hp
  rw [D.frontier_eq, ← circleMap_range_eq_trace] at hp
  obtain ⟨s, rfl⟩ := hp
  let q : Ici (0 : ℝ) := ⟨0, by simp⟩
  let U : Set (Ici (0 : ℝ)) := {t | 0 < t.val}
  let V : Set (LoopCircle × Ici (0 : ℝ)) := {p | 0 < p.2.val}
  have hU : Subtype.val '' U = Ioi (0 : ℝ) := by
    ext a
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv
    · intro ha
      exact ⟨⟨a, (show 0 < a from ha).le⟩, ha, rfl⟩
  have hq : q ∈ closure U := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, hU, closure_Ioi]
    exact q.property
  let e (t : Ici (0 : ℝ)) := D.map (s,t)
  have he : Continuous e := D.map.continuous.comp (continuous_const.prodMk continuous_id)
  have hE : e q = f.circleMap s := D.boundary s
  have hSub : e '' U ⊆ D.map '' V := by
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨(s,t),ht,rfl⟩
  rw [← hE]
  exact closure_mono (hSub.trans
    (D.inner_open.subset_interior_iff.mpr (image_subset_range _ _)))
    (mem_closure_image he.continuousAt hq)

/-- A simple actual curve crossing another simple curve just once is
metric-positive in its true free homotopy class. -/
theorem original_simple_single_crossing_positive
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (h : SingleCrossing f g) : g.PositiveHomotopyLength := by
  obtain ⟨p, hMeet, hAt⟩ := h
  have hSwap : SingleCrossing g f := ⟨p, by rw [inter_comm, hMeet], crossAt_swap hAt⟩
  have hDisk : IsEmpty (DiskBoundedBy g) := ⟨fun D => by
    let : CompactSpace ClosedDisk := by unfold ClosedDisk; infer_instance
    exact no_crossing_of_regular_closed_frontier g f hf hSwap _
      (isCompact_range D.map.continuous).isClosed D.frontier_eq
      (disk_boundary_approached_by_interior D)⟩
  have hEnd : IsEmpty (CuspEndBoundedBy g) := ⟨fun D =>
    no_crossing_of_regular_closed_frontier g f hf hSwap _ D.closedEmbedding.isClosed_range
      D.frontier_eq (cusp_boundary_approached_by_interior D)⟩
  exact WP.V5.Local.ConformalWitness.AnnulusTail.sl_simple_no_disk_no_end_positive Γ g hg hDisk hEnd

end WP.V5.Local.ConformalWitness.IntersectionCandidate
