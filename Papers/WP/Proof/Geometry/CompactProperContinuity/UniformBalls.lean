import Papers.WP.Proof.Geometry.CompactProperContinuity.CriticalRadii
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact

/-! Compactness turns genuine inward density into a UNIFORM radial margin.
The outer radial estimate needs no inward condition or geodesicity. -/
noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Topology
namespace WP.V5.MeasuredGeometry.CompactGlobal
variable {X : Type*} [MetricSpace X] [CompactSpace X]

theorem exists_uniform_inward_margin (o : X) (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hdense : closedBall o r ⊆ closure (ball o r)) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ ≤ r ∧ ∀ y ∈ closedBall o r,
      ∃ y' : X, dist y' o ≤ r-2*δ ∧ dist y y' < ε := by
  have hnear : ∀ y : closedBall o r, ∃ y' ∈ ball o r, dist y.val y' < ε/2 := by
    intro y
    exact Metric.mem_closure_iff.mp (hdense y.property) (ε/2) (half_pos hε)
  choose p hp hnear using hnear
  have hcover : closedBall o r ⊆ ⋃ y : closedBall o r, ball y.val (ε/2) := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,by simpa using half_pos hε⟩
  obtain ⟨F,hF⟩ := isClosed_closedBall.isCompact.elim_finite_subcover
    (fun y : closedBall o r => ball y.val (ε/2)) (fun _ => isOpen_ball) hcover
  have hev : ∀ᶠ δ : ℝ in 𝓝 0, ∀ y ∈ F, δ < (r-dist (p y) o)/2 := by
    rw [eventually_all_finset]
    intro y _
    exact Iio_mem_nhds (half_pos (sub_pos.mpr (hp y)))
  have hδpos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have hδr : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < r/2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hr))
  obtain ⟨δ,hδ,hδr,hδF⟩ := (hδpos.and (hδr.and (hev.filter_mono nhdsWithin_le_nhds))).exists
  refine ⟨δ,hδ,by linarith,?_⟩
  intro y hy
  obtain ⟨a,ha⟩ := mem_iUnion.mp (hF hy)
  obtain ⟨haF,hay⟩ := mem_iUnion.mp ha
  refine ⟨p a,?_,?_⟩
  · have hm := hδF a haF
    linarith
  · have hdist := hnear a
    have ht := dist_triangle y a.val (p a)
    change dist y a.val < ε/2 at hay
    linarith

theorem exists_uniform_outer_margin (o : X) (r ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ closedBall o (r+2*δ) ⊆ thickening ε (closedBall o r) := by
  let F : Set X := (thickening ε (closedBall o r))ᶜ
  have hF : IsCompact F := isOpen_thickening.isClosed_compl.isCompact
  have hval : ∀ y ∈ F, r < dist y o := by
    intro y hy
    by_contra hn
    exact hy (self_subset_thickening hε _ (show y ∈ closedBall o r from le_of_not_gt hn))
  obtain ⟨a,ha,hall⟩ := hF.exists_forall_le' (by fun_prop) hval
  refine ⟨(a-r)/4,by linarith,?_⟩
  intro y hy
  by_contra hn
  have h := hall y hn
  change dist y o ≤ r+2*((a-r)/4) at hy
  linarith

end WP.V5.MeasuredGeometry.CompactGlobal
