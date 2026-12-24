import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.OneBoundaryLiftExterior
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicDiskNeighborhood

/-! A lifted Jordan circle cuts off a compact disk rather than an infinite exterior. -/

noncomputable section

open Set Metric Topology

namespace WP.V5.Stage1.FGCore

private theorem plane_outside_disk_connected :
    IsConnected ((closedBall (0 : ℂ) 1)ᶜ) := by
  refine ⟨⟨(2 : ℂ),by norm_num [mem_closedBall]⟩,?_⟩
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let r := max (dist x 0) (dist y 0) + 1
  have hxR : x ∈ ball (0 : ℂ) r := mem_ball.mpr
    ((le_max_left _ _).trans_lt (lt_add_one _))
  have hyR : y ∈ ball (0 : ℂ) r := mem_ball.mpr
    ((le_max_right _ _).trans_lt (lt_add_one _))
  exact ⟨ball (0 : ℂ) r \ closedBall (0 : ℂ) 1,fun _ hz => hz.2,
    ⟨hxR,hx⟩,⟨hyR,hy⟩,WP.Spectral.RelativeGeodesic.isPreconnected_unit_annulus r⟩

/-- The actual Jordan disk on the side away from an unbounded regular
closed carrier is the closure of one true exterior component. -/
theorem jordan_circle_cuts_off_compact_exterior {X : Type*} [TopologicalSpace X]
    (A : Set X) (hA : closure (interior A) = A) (hConn : IsPreconnected (interior A))
    (hNotComp : ¬ IsCompact A) (e : ℂ ≃ₜ X)
    (hBoundary : e '' sphere (0 : ℂ) 1 ⊆ frontier A) :
    ∃ x ∈ Aᶜ, frontier (connectedComponentIn Aᶜ x) = e '' sphere (0 : ℂ) 1 ∧
      IsCompact (closure (connectedComponentIn Aᶜ x)) := by
  let S := e '' sphere (0 : ℂ) 1
  let U := e '' ball (0 : ℂ) 1
  let V := e '' ((closedBall (0 : ℂ) 1)ᶜ)
  have hFrontU : frontier U = S := by
    change frontier (e '' ball (0 : ℂ) 1) = e '' sphere (0 : ℂ) 1
    rw [←e.image_frontier,frontier_ball _ one_ne_zero]
  have hCompU : IsCompact (closure U) := by
    change IsCompact (closure (e '' ball (0 : ℂ) 1))
    rw [←e.image_closure,closure_ball _ one_ne_zero]
    exact (isCompact_closedBall (0 : ℂ) 1).image e.continuous
  have hU : IsOpen U := e.isOpenMap _ isOpen_ball
  have hV : IsOpen V := e.isOpenMap _ isClosed_closedBall.isOpen_compl
  have hUV : Disjoint U V := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact hy (e.injective he ▸ ball_subset_closedBall hx)
  have hBoth : U ∪ V = Sᶜ := by
    change e '' ball (0 : ℂ) 1 ∪ e '' (closedBall (0 : ℂ) 1)ᶜ =
      (e '' sphere (0 : ℂ) 1)ᶜ
    rw [←image_union,←e.image_compl]
    congr 1
    ext z
    change dist z 0 < 1 ∨ ¬ dist z 0 ≤ 1 ↔ ¬ dist z 0 = 1
    exact ⟨fun h he => h.elim (fun hl => hl.ne he) (fun hg => hg he.le),
      fun h => (lt_or_gt_of_ne h).imp id not_le_of_gt⟩
  have hIn : interior A ⊆ U ∪ V := by
    rw [hBoth]
    intro z hz hS
    exact disjoint_interior_frontier.le_bot ⟨hz,hBoundary hS⟩
  have hACl : IsClosed A := hA ▸ isClosed_closure
  have hSide : interior A ⊆ V := by
    rcases hConn.subset_or_subset hU hV hUV hIn with h | h
    · exact (hNotComp (hCompU.of_isClosed_subset hACl (hA ▸ closure_mono h))).elim
    · exact h
  have hUA : U ⊆ Aᶜ := by
    have hVA : A ⊆ closure V := hA ▸ closure_mono hSide
    have hClV : closure V ⊆ Uᶜ := closure_minimal (disjoint_left.mp hUV.symm) hU.isClosed_compl
    exact disjoint_left.mp (disjoint_left.mpr fun z hz ha => hClV (hVA ha) hz)
  have hUC : IsConnected U :=
    ((convex_ball _ _).isConnected ⟨0,mem_ball_self zero_lt_one⟩).image _ e.continuous.continuousOn
  obtain ⟨x,hx⟩ := hUC.nonempty
  have hEq : connectedComponentIn Aᶜ x = U := by
    apply le_antisymm _ (hUC.isPreconnected.subset_connectedComponentIn hx hUA)
    have hCov : connectedComponentIn Aᶜ x ⊆ U ∪ V := by
      rw [hBoth]
      intro y hy hS
      exact connectedComponentIn_subset Aᶜ x hy (hACl.frontier_subset (hBoundary hS))
    exact Or.resolve_right
      (isPreconnected_connectedComponentIn.subset_or_subset hU hV hUV hCov)
      (fun h => hUV.le_bot ⟨hx,h (mem_connectedComponentIn (hUA hx))⟩)
  exact ⟨x,hUA hx,hEq.symm ▸ hFrontU,hEq.symm ▸ hCompU⟩

end WP.V5.Stage1.FGCore
