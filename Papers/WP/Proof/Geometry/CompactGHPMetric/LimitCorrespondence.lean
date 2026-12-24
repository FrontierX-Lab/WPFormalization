import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sequences

/-! The compact correspondence argument for the zero-distance direction
of the ordinary rooted compact GHP metric theorem. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter TopologicalSpace
open scoped Topology

namespace WP.V5.MeasuredGeometry

private theorem exists_close_point {A : Type*} [MetricSpace A]
    (C D : NonemptyCompacts A) {x : A} (hx : x ∈ C) {ε : ℝ} (hε : dist C D < ε) :
    ∃ y ∈ D, dist x y < ε := by
  rw [TopologicalSpace.NonemptyCompacts.dist_eq] at hε
  exact exists_dist_lt_of_hausdorffDist_lt hx hε
    (hausdorffEDist_ne_top_of_nonempty_of_bounded C.nonempty D.nonempty
      C.isCompact.isBounded D.isCompact.isBounded)

private theorem mem_compact_of_close_points {A : Type*} [MetricSpace A]
    {S : Set A} (hS : IsCompact S) {x : A}
    (h : ∀ ε > 0, ∃ y ∈ S, dist x y < ε) : x ∈ S := by
  rw [← hS.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y,hy,hd⟩ := h ε hε
  exact ⟨y,hy,by simpa only [dist_comm] using hd⟩

/-- Any sequence of compact correspondences between two fixed compact
carriers with distortions tending to zero has a subsequence uniformly
approaching the graph of a rooted isometry. -/
theorem rooted_isometry_of_vanishing_correspondence
    {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    (o : X) (p : Y) (C : ℕ → NonemptyCompacts (X × Y))
    (hRoot : ∀ n, (o, p) ∈ C n)
    (hLeft : ∀ n x, ∃ y, (x, y) ∈ C n) (hRight : ∀ n y, ∃ x, (x, y) ∈ C n)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hDist : ∀ n u v, u ∈ C n → v ∈ C n → |dist u.1 v.1 - dist u.2 v.2| ≤ δ n) :
    ∃ (e : X ≃ᵢ Y) (k : ℕ → ℕ), StrictMono k ∧ e o = p ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ u ∈ C (k n), dist (e u.1) u.2 < ε := by
  obtain ⟨D,k,hk,hD⟩ := CompactSpace.tendsto_subseq C
  have hD₀ := tendsto_iff_dist_tendsto_zero.mp hD
  have hNear (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, dist (C (k n)) D < ε :=
    hD₀.eventually (gt_mem_nhds hε)
  have hDo : (o, p) ∈ D := by
    apply mem_compact_of_close_points D.isCompact
    intro ε hε
    obtain ⟨n,hn⟩ := (hNear ε hε).exists
    exact exists_close_point (C (k n)) D (hRoot (k n)) hn
  have hDL (x : X) : ∃ y, (x,y) ∈ D := by
    suffices hx : x ∈ Prod.fst '' (D : Set (X × Y)) by
      obtain ⟨u,hu,rfl⟩ := hx
      exact ⟨u.2,hu⟩
    apply mem_compact_of_close_points (D.isCompact.image continuous_fst)
    intro ε hε
    obtain ⟨n,hn⟩ := (hNear ε hε).exists
    obtain ⟨y,hy⟩ := hLeft (k n) x
    obtain ⟨u,hu,hd⟩ := exists_close_point (C (k n)) D hy hn
    rw [Prod.dist_eq] at hd
    exact ⟨u.1,⟨u,hu,rfl⟩,lt_of_le_of_lt (le_max_left _ _) hd⟩
  have hDR (y : Y) : ∃ x, (x,y) ∈ D := by
    suffices hy : y ∈ Prod.snd '' (D : Set (X × Y)) by
      obtain ⟨u,hu,rfl⟩ := hy
      exact ⟨u.1,hu⟩
    apply mem_compact_of_close_points (D.isCompact.image continuous_snd)
    intro ε hε
    obtain ⟨n,hn⟩ := (hNear ε hε).exists
    obtain ⟨x,hx⟩ := hRight (k n) y
    obtain ⟨u,hu,hd⟩ := exists_close_point (C (k n)) D hx hn
    rw [Prod.dist_eq] at hd
    exact ⟨u.2,⟨u,hu,rfl⟩,lt_of_le_of_lt (le_max_right _ _) hd⟩
  have hDEq (u v : X × Y) (hu : u ∈ D) (hv : v ∈ D) : dist u.1 v.1 = dist u.2 v.2 := by
    by_contra h
    let ε := |dist u.1 v.1 - dist u.2 v.2| / 6
    have hε : 0 < ε := by dsimp [ε]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr h)) (by norm_num)
    have hSmall := (hδ.comp hk.tendsto_atTop).eventually (gt_mem_nhds hε)
    obtain ⟨n,hn,hn'⟩ := ((hNear ε hε).and hSmall).exists
    have hDC : dist D (C (k n)) < ε := by rwa [dist_comm]
    obtain ⟨u',hu',hU⟩ := exists_close_point D (C (k n)) hu hDC
    obtain ⟨v',hv',hV⟩ := exists_close_point D (C (k n)) hv hDC
    have hF (a b : X × Y) : dist a.1 b.1 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hS (a b : X × Y) : dist a.2 b.2 ≤ dist a b := by rw [Prod.dist_eq]; exact le_max_right _ _
    have hU' := (dist_dist_dist_le u.1 v.1 u'.1 v'.1).trans (add_le_add (hF u u') (hF v v'))
    have hV' := (dist_dist_dist_le u.2 v.2 u'.2 v'.2).trans (add_le_add (hS u u') (hS v v'))
    have hNearDist := hDist (k n) u' v' hu' hv'
    have hAbs := abs_sub_le (dist u.1 v.1) (dist u'.1 v'.1) (dist u.2 v.2)
    have hAbs' := abs_sub_le (dist u'.1 v'.1) (dist u'.2 v'.2) (dist u.2 v.2)
    rw [Real.dist_eq] at hU' hV'
    rw [abs_sub_comm (dist u'.2 v'.2)] at hAbs'
    change δ (k n) < ε at hn'
    dsimp only [ε] at hε hn' hU hV
    linarith
  choose f hf using hDL
  have hI : Isometry f := Isometry.of_dist_eq fun x y => (hDEq (x, f x) (y, f y) (hf x) (hf y)).symm
  have hUnique (x : X) (y : Y) (h : (x,y) ∈ D) : f x = y := by
    apply dist_eq_zero.mp
    have he := hDEq (x, f x) (x,y) (hf x) h
    change dist x x = dist (f x) y at he
    simpa only [dist_self] using he.symm
  have hfSurj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := hDR y
    exact ⟨x,hUnique x y hx⟩
  let e : X ≃ᵢ Y := ⟨Equiv.ofBijective f ⟨hI.injective,hfSurj⟩, hI⟩
  refine ⟨e,k,hk,hUnique o p hDo,?_⟩
  intro ε hε
  filter_upwards [hNear (ε / 2) (half_pos hε)] with n hn u hu
  obtain ⟨v,hv,hv'⟩ := exists_close_point (C (k n)) D hu hn
  have hF : dist (e u.1) v.2 = dist u.1 v.1 := by
    change dist (f u.1) v.2 = _
    rw [← hUnique v.1 v.2 hv, hI.dist_eq]
  have hmono := dist_triangle (e u.1) v.2 u.2
  rw [hF, dist_comm v.2] at hmono
  rw [Prod.dist_eq, max_lt_iff] at hv'
  linarith [hv'.1,hv'.2]

end WP.V5.MeasuredGeometry
