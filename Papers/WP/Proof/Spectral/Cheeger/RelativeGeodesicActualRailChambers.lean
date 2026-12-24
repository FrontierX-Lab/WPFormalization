import Mathlib.Algebra.Ring.Periodic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Local.CutTree.Classical
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingCoordinates

/-! Actual cut chambers traversed by the literal periodic lift and its return through one rail. -/


/-! Consecutive transverse crossings of the actual lifted walls give the
successive chambers and edges of the native dual tree. -/

noncomputable section
set_option autoImplicit false

open Filter Metric Set Topology
open scoped UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree

namespace WP.Spectral.RelativeGeodesic

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- Each edge is the actual lifted wall hit at the right endpoint of its
parameter interval. Both adjacent chambers are the original connected
components of the upstairs complement. -/
structure NativeChamberWalk (q : ℝ → ℍ) (event : ℤ → ℝ) where
  chamber : ℤ → Vertex Γ cut
  wall : ℤ → LiftedWall Γ cut
  image_subset_chamber : ∀ i, q '' Ioo (event i) (event (i + 1)) ⊆
    componentRegion Γ cut (chamber i)
  hits_wall : ∀ i, q (event (i + 1)) ∈ (wall i).val
  chambers_differ : ∀ i, chamber i ≠ chamber (i + 1)
  left_frontier : ∀ i, (wall i).val ⊆ frontier (componentRegion Γ cut (chamber i))
  right_frontier : ∀ i, (wall i).val ⊆ frontier (componentRegion Γ cut (chamber (i + 1)))

theorem NativeChamberWalk.adjacent {q : ℝ → ℍ} {event : ℤ → ℝ}
    (W : NativeChamberWalk Γ cut q event) (i : ℤ) :
    (dualGraph Γ cut).Adj (W.chamber i) (W.chamber (i + 1)) :=
  ⟨W.chambers_differ i, W.wall i, W.left_frontier i, W.right_frontier i⟩

private theorem same_chamber_at_point {x : ℍ} {c d : Vertex Γ cut}
    (hc : x ∈ componentRegion Γ cut c) (hd : x ∈ componentRegion Γ cut d) :
    c = d :=
  hc.2.symm.trans hd.2

private theorem no_consecutive_event_between {event : ℤ → ℝ} (hStrict : StrictMono event)
    (i : ℤ) {t : ℝ} (ht : t ∈ Ioo (event i) (event (i + 1))) :
    t ∉ range event := by
  rintro ⟨j, rfl⟩
  have hij : i < j := (hStrict.lt_iff_lt).mp ht.1
  have hji : j < i + 1 := (hStrict.lt_iff_lt).mp ht.2
  omega

/-- The native local two-chamber theorem turns the actual crossing sign
into adjacency and identifies the wall carrying both frontiers. -/
theorem exists_native_chamber_walk
    (hCut : IsSimpleCut Γ cut) (q : ℝ → ℍ) (hq : Continuous q)
    (event : ℤ → ℝ) (hStrict : StrictMono event)
    (hEvents : ∀ t, q t ∉ cutOpen Γ cut ↔ t ∈ range event)
    (hCross : ∀ i (L : LiftedWall Γ cut), q (event i) ∈ L.val →
      ∃ S ∈ 𝓝 (event i), ∀ a ∈ S, a < event i → ∀ b ∈ S, event i < b →
        (wallValue Γ cut L (q a) < 0 ∧ 0 < wallValue Γ cut L (q b)) ∨
        (0 < wallValue Γ cut L (q a) ∧ wallValue Γ cut L (q b) < 0)) :
    Nonempty (NativeChamberWalk Γ cut q event) := by
  let J (i : ℤ) := Ioo (event i) (event (i + 1))
  have hInside (i : ℤ) : q '' J i ⊆ cutOpen Γ cut := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hOff
    exact no_consecutive_event_between hStrict i hs ((hEvents s).mp hOff)
  let middle (i : ℤ) := (event i + event (i + 1)) / 2
  have hMiddle (i : ℤ) : middle i ∈ J i := by
    have hi : event i < event (i + 1) := hStrict (by omega)
    exact ⟨by dsimp only [middle]; linarith, by dsimp only [middle]; linarith⟩
  let z (i : ℤ) : CutPoint Γ cut := ⟨q (middle i), hInside i (mem_image_of_mem q (hMiddle i))⟩
  let v (i : ℤ) : Vertex Γ cut := ConnectedComponents.mk (z i)
  have hRegion (i : ℤ) : q '' J i ⊆ componentRegion Γ cut (v i) := by
    rw [componentRegion_eq_componentIn Γ cut (v i) (z i) rfl]
    exact (isPreconnected_Ioo.image q hq.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem q (hMiddle i)) (hInside i)
  have hHit (i : ℤ) : ∃ L : LiftedWall Γ cut, q (event (i + 1)) ∈ L.val := by
    have hn := (hEvents (event (i + 1))).mpr (mem_range_self (i + 1))
    change q (event (i + 1)) ∉ (projection Γ ⁻¹' downstairsCut Γ cut)ᶜ at hn
    rw [mem_compl_iff, not_not, preimage_downstairsCut_eq_liftedWalls] at hn
    exact mem_iUnion.mp hn
  let L (i : ℤ) := (hHit i).choose
  have hL (i : ℤ) : q (event (i + 1)) ∈ (L i).val := (hHit i).choose_spec
  have hBorder (i : ℤ) :
      v i ≠ v (i + 1) ∧ (L i).val ⊆ frontier (componentRegion Γ cut (v i)) ∧
        (L i).val ⊆ frontier (componentRegion Γ cut (v (i + 1))) := by
    obtain ⟨c, d, hcd, ⟨x, hx, hxPos⟩, ⟨y, hy, hyNeg⟩, hc, hd, hGerms⟩ :=
      wall_two_chambers Γ cut hCut (L i)
    obtain ⟨U, hU, hCenter, hCover⟩ := hGerms _ (hL i)
    have hPos {z : ℍ} (hz : z ∈ U) (hs : 0 < wallValue Γ cut (L i) z) :
        z ∈ componentRegion Γ cut c := by
      rcases hCover hz with (hWall | hC) | hD
      · exact False.elim (hs.ne' ((wallValue_eq_zero_iff Γ cut (L i) z).mpr hWall))
      · exact hC
      · exact False.elim (hyNeg.not_gt ((same_wall_sign_of_component Γ cut (L i) d hD hy).mp hs))
    have hNeg {z : ℍ} (hz : z ∈ U) (hs : wallValue Γ cut (L i) z < 0) :
        z ∈ componentRegion Γ cut d := by
      rcases hCover hz with (hWall | hC) | hD
      · exact False.elim (hs.ne ((wallValue_eq_zero_iff Γ cut (L i) z).mpr hWall))
      · exact False.elim (hs.not_gt ((same_wall_sign_of_component Γ cut (L i) c hx hC).mp hxPos))
      · exact hD
    obtain ⟨S, hS, hSign⟩ := hCross (i + 1) (L i) (hL i)
    have hUS : S ∩ q ⁻¹' U ∈ 𝓝 (event (i + 1)) :=
      inter_mem hS (hq.continuousAt (hU.mem_nhds hCenter))
    have hi : event i < event (i + 1) := hStrict (by omega)
    have hj : event (i + 1) < event (i + 1 + 1) := hStrict (by omega)
    obtain ⟨⟨s, hs, hsS, hsU⟩, ⟨t, ht, htS, htU⟩⟩ :=
      exists_points_left_right_in_nhds hi hj hUS
    have hsV : q s ∈ componentRegion Γ cut (v i) := hRegion i (mem_image_of_mem q hs)
    have htV : q t ∈ componentRegion Γ cut (v (i + 1)) :=
      hRegion (i + 1) (mem_image_of_mem q ht)
    obtain ⟨hsa, htb⟩ | ⟨hsa, htb⟩ := hSign s hsS hs.2 t htS ht.1
    · have hl := same_chamber_at_point Γ cut hsV (hNeg hsU hsa)
      have hr := same_chamber_at_point Γ cut htV (hPos htU htb)
      simpa only [hl, hr] using
        (show d ≠ c ∧ (L i).val ⊆ frontier (componentRegion Γ cut d) ∧
          (L i).val ⊆ frontier (componentRegion Γ cut c) from ⟨hcd.symm, hd, hc⟩)
    · have hl := same_chamber_at_point Γ cut hsV (hPos hsU hsa)
      have hr := same_chamber_at_point Γ cut htV (hNeg htU htb)
      simpa only [hl, hr] using
        (show c ≠ d ∧ (L i).val ⊆ frontier (componentRegion Γ cut c) ∧
          (L i).val ⊆ frontier (componentRegion Γ cut d) from ⟨hcd, hc, hd⟩)
  exact ⟨⟨v, L, hRegion, hL, fun i => (hBorder i).1, fun i => (hBorder i).2.1,
    fun i => (hBorder i).2.2⟩⟩

/-- The same original deck period in the lifted curve acts on the actual
chambers, with no choice of a different representation of the tree. -/
theorem NativeChamberWalk.chamber_periodic
    {q : ℝ → ℍ} {event : ℤ → ℝ} (W : NativeChamberWalk Γ cut q event)
    (hStrict : StrictMono event) (g : Deck Γ)
    (hDeck : ∀ t, q (t + 1) = (g : PSL2) • q t) (period : ℤ)
    (hPeriod : ∀ i, event (i + period) = event i + 1) :
    ∀ i, W.chamber (i + period) = componentAction Γ cut g (W.chamber i) := by
  intro i
  let s := (event i + event (i + 1)) / 2
  have hlt : event i < event (i + 1) := hStrict (by omega)
  have hs : s ∈ Ioo (event i) (event (i + 1)) :=
    ⟨by dsimp only [s]; linarith, by dsimp only [s]; linarith⟩
  have hs' : s + 1 ∈ Ioo (event (i + period)) (event (i + period + 1)) := by
    rw [hPeriod, show i + period + 1 = i + 1 + period by omega, hPeriod]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hSource := W.image_subset_chamber i (mem_image_of_mem q hs)
  have hTarget := W.image_subset_chamber (i + period) (mem_image_of_mem q hs')
  have hMapped : q (s + 1) ∈ componentRegion Γ cut (componentAction Γ cut g (W.chamber i)) := by
    rw [componentRegion_move Γ cut g (W.chamber i), hDeck s]
    exact mem_image_of_mem _ hSource
  exact same_chamber_at_point Γ cut hTarget hMapped


end WP.Spectral.RelativeGeodesic

end


/-! A bounded sequence of genuine chamber crossings must recross its last
wall at some pair of consecutive crossings. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

open SimpleGraph

private theorem tree_closer_neighbor_is_penultimate
    {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree) (base x y : V)
    (hxy : G.Adj x y) (hNear : G.dist base y < G.dist base x)
    {p : G.Walk base x} (hp : p.IsPath) (hpLen : p.length = G.dist base x) :
    p.penultimate = y := by
  obtain ⟨q, hq, hqLen⟩ := hTree.connected.exists_path_of_dist base y
  have hy : y ∈ p.support := by
    by_contra hn
    have hx := hTree.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hq hp hxy.symm hn
    have heq := hTree.isAcyclic.path_concat hp hq hxy hx
    rw [← hqLen, heq, p.length_concat, hpLen] at hNear
    omega
  have heq := hTree.isAcyclic.path_concat hq hp hxy.symm hy
  rw [heq, q.penultimate_concat]

/-- A bi-infinite chamber walk at bounded distance from a fixed chamber
uses one edge followed immediately by the same edge in the other direction. -/
theorem bounded_tree_walk_has_return
    {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree) (base : V)
    (walk : ℤ → V) (hAdj : ∀ i, G.Adj (walk i) (walk (i + 1)))
    (R : ℕ) (hBound : ∀ i, G.dist base (walk i) ≤ R) :
    ∃ i : ℤ, walk (i - 1) = walk (i + 1) := by
  let d (i : ℤ) := G.dist base (walk i)
  have hFinite : (range d).Finite :=
    (finite_Iic R).subset (by rintro _ ⟨i, rfl⟩; exact hBound i)
  let S := hFinite.toFinset
  have hS : S.Nonempty := ⟨d 0, hFinite.mem_toFinset.mpr (mem_range_self 0)⟩
  let distance := S.max' hS
  have hMem : distance ∈ range d := hFinite.mem_toFinset.mp (S.max'_mem hS)
  obtain ⟨i, hi⟩ := hMem
  refine ⟨i, ?_⟩
  have hLeft : G.Adj (walk i) (walk (i - 1)) := by
    simpa only [sub_add_cancel] using (hAdj (i - 1)).symm
  have hRight : G.Adj (walk i) (walk (i + 1)) := hAdj i
  have hNear (j : ℤ) (h : G.Adj (walk i) (walk j)) : d j < d i := by
    have hj : d j ≤ d i := hi.symm ▸ S.le_max' _ (hFinite.mem_toFinset.mpr (mem_range_self j))
    have hNe : d i ≠ d j := hTree.dist_ne_of_adj base h
    exact lt_of_le_of_ne hj hNe.symm
  obtain ⟨p, hp, hLen⟩ := hTree.connected.exists_path_of_dist base (walk i)
  have hPrev := tree_closer_neighbor_is_penultimate hTree base (walk i) (walk (i - 1))
    hLeft (hNear (i - 1) hLeft) hp hLen
  have hNext := tree_closer_neighbor_is_penultimate hTree base (walk i) (walk (i + 1))
    hRight (hNear (i + 1) hRight) hp hLen
  exact hPrev.symm.trans hNext

private theorem le_dist_of_graph_hom
    {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree) (φ : G →g G) (u v : V) :
    G.dist (φ u) (φ v) ≤ G.dist u v := by
  obtain ⟨p, _, hp⟩ := hTree.connected.exists_path_of_dist u v
  simpa only [p.length_map, hp] using dist_le (p.map φ)

theorem tree_distance_preserved_by_iso
    {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree) (φ : G ≃g G) (u v : V) :
    G.dist (φ u) (φ v) = G.dist u v := by
  apply le_antisymm (le_dist_of_graph_hom hTree φ.toHom u v)
  have h := le_dist_of_graph_hom hTree φ.symm.toHom (φ u) (φ v)
  change G.dist (φ.symm (φ u)) (φ.symm (φ v)) ≤ _ at h
  change G.dist u v ≤ G.dist (φ u) (φ v)
  simpa only [RelIso.symm_apply_apply] using h

/-- For a periodic lift whose deck action fixes a chamber, the finite
chamber walk in one period has an immediate wall recrossing, allowing a
return interval to start across the parameter seam. -/
theorem equivariant_periodic_tree_walk_has_return
    {V : Type*} {G : SimpleGraph V} (hTree : G.IsTree)
    (base : V) (φ : G ≃g G) (hBase : φ base = base)
    (walk : ℤ → V) (hAdj : ∀ i, G.Adj (walk i) (walk (i + 1)))
    (period : ℤ) (hPeriod : 0 < period) (hAction : ∀ i, walk (i + period) = φ (walk i)) :
    ∃ i : ℤ, walk (i - 1) = walk (i + 1) := by
  let d (i : ℤ) := G.dist base (walk i)
  have hp : Function.Periodic d period := by
    intro i
    change G.dist base (walk (i + period)) = G.dist base (walk i)
    rw [hAction]
    simpa only [hBase] using tree_distance_preserved_by_iso hTree φ base (walk i)
  let S := (Finset.Ico 0 period).image d
  have hS : S.Nonempty := ⟨d 0, Finset.mem_image.mpr
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, hPeriod⟩, rfl⟩⟩
  refine bounded_tree_walk_has_return hTree base walk hAdj (S.max' hS) (fun i => ?_)
  have hMod : d (i % period) = d i := by
    rw [Int.emod_def, mul_comm period (i / period)]
    have h := hp.sub_zsmul_eq (x := i) (i / period)
    simpa [zsmul_eq_mul] using h
  have hRem : i % period ∈ Finset.Ico 0 period := Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ (ne_of_gt hPeriod), Int.emod_lt_of_pos _ hPeriod⟩
  have hMem : d (i % period) ∈ S := Finset.mem_image.mpr ⟨_, hRem, rfl⟩
  change d i ≤ S.max' hS
  rw [← hMod]
  exact S.le_max' _ hMem


end WP.Spectral.RelativeGeodesic

end


/-! A closed lifted curve with its original period returns across an actual
wall, and the two arms avoid already positioned contours. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1.CoherentLift WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- Between consecutive genuine crossing events, find a return to one
lifted wall before one full original period, with its true chamber and
the original projected avoidance of the previously positioned contours. -/
theorem exists_native_single_wall_return
    (hCut : IsSimpleCut Γ cut) (l : SL2Lift (Deck Γ))
    (q : ℝ → ℍ) (hq : Continuous q) (g : l.group)
    (hDeck : ∀ t, q (t + 1) = (g : SL(2, ℝ)) • q t)
    (fixedWall : LiftedWall Γ cut)
    (hFixed : l.equivalence g ∈ wallStabilizer Γ cut fixedWall)
    (event : ℤ → ℝ) (hStrict : StrictMono event) {period : ℕ} (hPeriodPos : 0 < period)
    (hPeriod : ∀ i, event (i + (period : ℤ)) = event i + 1)
    (hEvents : ∀ t, q t ∉ cutOpen Γ cut ↔ t ∈ range event)
    (hCross : ∀ i (L : LiftedWall Γ cut), q (event i) ∈ L.val →
      ∃ S ∈ 𝓝 (event i), ∀ a ∈ S, a < event i → ∀ b ∈ S, event i < b →
        (wallValue Γ cut L (q a) < 0 ∧ 0 < wallValue Γ cut L (q b)) ∨
        (0 < wallValue Γ cut L (q a) ∧ wallValue Γ cut L (q b) < 0))
    {ι : Type*} (placed : ι → ClosedLoop (OrbitSurface Γ))
    (hAvoidCurve : ∀ i, Disjoint (placed i).trace (projection Γ '' range q))
    (hAvoidCut : ∀ i, Disjoint (placed i).trace (downstairsCut Γ cut)) :
    ∃ (i : ℤ) (L : LiftedWall Γ cut) (c : Vertex Γ cut),
      q (event i) ∈ L.val ∧ q (event (i + 1)) ∈ L.val ∧
      event (i + 1) < event i + 1 ∧
      q '' Ioo (event i) (event (i + 1)) ⊆ componentRegion Γ cut c ∧
      L.val ⊆ frontier (componentRegion Γ cut c) ∧
      ∀ j, Disjoint (placed j).trace
        (projection Γ '' (q '' Icc (event i) (event (i + 1)) ∪ L.val)) := by
  obtain ⟨W⟩ := exists_native_chamber_walk Γ cut hCut q hq event hStrict hEvents hCross
  let g' := l.equivalence g
  have hDeckPsl (t : ℝ) : q (t + 1) = (g' : PSL2) • q t :=
    (hDeck t).trans (lift_action (Deck Γ) l g (q t)).symm
  have hWalkPeriod := W.chamber_periodic Γ cut hStrict g' hDeckPsl (period : ℤ) hPeriod
  obtain ⟨base, _, _, hBaseWall, _, _⟩ := native_wall_has_adjacent_edge Γ cut hCut fixedWall
  have hBase := wallStabilizer_fixes_chamber Γ cut hCut fixedWall g' hFixed base hBaseWall
  let G := dualGraph Γ cut
  let φ : G ≃g G :=
    { toEquiv := componentAction Γ cut g'
      map_rel_iff' := fun {a b} => native_dualGraph_adj_equivariant Γ cut g' a b }
  have hφ : φ base = base := hBase
  have hTwo : 2 ≤ period := by
    by_contra hn
    have hOne : period = 1 := by omega
    have hEq : W.chamber 1 = φ (W.chamber 0) := by simpa [hOne, φ] using hWalkPeriod 0
    have hDist : G.dist base (W.chamber 1) = G.dist base (W.chamber 0) := by
      rw [hEq]
      simpa only [hφ] using
        tree_distance_preserved_by_iso (native_dualGraph_isTree Γ cut hCut) φ base (W.chamber 0)
    exact (native_dualGraph_isTree Γ cut hCut).dist_ne_of_adj base
      (W.adjacent Γ cut 0) hDist.symm
  obtain ⟨i, hReturn⟩ := equivariant_periodic_tree_walk_has_return
    (native_dualGraph_isTree Γ cut hCut) base φ hφ W.chamber (W.adjacent Γ cut)
    (period : ℤ) (by exact_mod_cast hPeriodPos) hWalkPeriod
  let L := W.wall i
  have hBack : W.wall (i - 1) = L := by
    have hh : W.chamber (i - 1) ≠ W.chamber i := by
      simpa only [sub_add_cancel] using W.chambers_differ (i - 1)
    have hA : (W.wall (i - 1)).val ⊆ frontier (componentRegion Γ cut (W.chamber i)) := by
      simpa only [sub_add_cancel] using W.right_frontier (i - 1)
    have hB : L.val ⊆ frontier (componentRegion Γ cut (W.chamber (i - 1))) :=
      hReturn.symm ▸ W.right_frontier i
    exact common_wall_unique Γ cut hCut hh (W.left_frontier (i - 1)) hA hB (W.left_frontier i)
  have hFirst : q (event i) ∈ L.val := by
    simpa only [sub_add_cancel, hBack] using W.hits_wall (i - 1)
  have hLength : event (i + 1) < event i + 1 := by
    have hIdx : i + 1 < i + (period : ℤ) := by omega
    exact hPeriod i ▸ hStrict hIdx
  refine ⟨i, L, W.chamber i, hFirst, W.hits_wall i, hLength, W.image_subset_chamber i,
    W.left_frontier i, ?_⟩
  intro j
  apply disjoint_left.mpr
  rintro _ hp ⟨x, hx, rfl⟩
  obtain hCurve | hWall := hx
  · exact disjoint_left.mp (hAvoidCurve j) hp
      (mem_image_of_mem _ (image_subset_range _ _ hCurve))
  · have hIn : x ∈ ⋃ K : LiftedWall Γ cut, K.val := mem_iUnion.mpr ⟨L, hWall⟩
    have hDownstairs : projection Γ x ∈ downstairsCut Γ cut := by
      change x ∈ projection Γ ⁻¹' downstairsCut Γ cut
      rw [preimage_downstairsCut_eq_liftedWalls]
      exact hIn
    exact disjoint_left.mp (hAvoidCut j) hp hDownstairs


end WP.Spectral.RelativeGeodesic

end


/-! Use a deck-equivariant rendering of the frozen native cut, while
keeping the original SL quotient, lift and parameters. -/

noncomputable section
set_option autoImplicit false

open Filter Set Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Γ : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Γ)

/-- Transfer the native return to the actual rendered rails. In particular
the avoidance statement uses the given original SL quotient projection,
while the repeated wall is selected by the actual frozen PSL tree. -/
theorem exists_rendered_single_wall_return
    (hCut : IsSimpleCut Γ cut) (l : SL2Lift (Deck Γ))
    (H : ℍ ≃ₜ ℍ) (hEquiv : ∀ (δ : l.group) z, H (δ • z) = δ • H z)
    (q : ℝ → ℍ) (hq : Continuous q) (g : l.group)
    (hDeck : ∀ t, q (t + 1) = g • q t)
    (fixedWall : LiftedWall Γ cut)
    (hFixed : l.equivalence g ∈ wallStabilizer Γ cut fixedWall)
    (event : ℤ → ℝ) (hStrict : StrictMono event) {period : ℕ} (hPeriodPos : 0 < period)
    (hPeriod : ∀ i, event (i + (period : ℤ)) = event i + 1)
    (hEvents : ∀ t, q t ∉ H '' cutOpen Γ cut ↔ t ∈ range event)
    (hCross : ∀ i (L : LiftedWall Γ cut), q (event i) ∈ H '' L.val →
      ∃ S ∈ 𝓝 (event i), ∀ a ∈ S, a < event i → ∀ b ∈ S, event i < b →
        (wallValue Γ cut L (H.symm (q a)) < 0 ∧ 0 < wallValue Γ cut L (H.symm (q b))) ∨
        (0 < wallValue Γ cut L (H.symm (q a)) ∧ wallValue Γ cut L (H.symm (q b)) < 0))
    {ι : Type*} (placed : ι → ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface l.group))
    (hAvoidCurve : ∀ i, Disjoint (placed i).trace
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group '' range q))
    (hAvoidWalls : ∀ i, Disjoint (placed i).trace
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
        (H '' ⋃ L : LiftedWall Γ cut, L.val))) :
    ∃ (i : ℤ) (L : LiftedWall Γ cut) (c : Vertex Γ cut),
      q (event i) ∈ H '' L.val ∧ q (event (i + 1)) ∈ H '' L.val ∧
      event (i + 1) < event i + 1 ∧
      q '' Ioo (event i) (event (i + 1)) ⊆ H '' componentRegion Γ cut c ∧
      H '' L.val ⊆ frontier (H '' componentRegion Γ cut c) ∧
      ∀ j, Disjoint (placed j).trace
        (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ''
          (q '' Icc (event i) (event (i + 1)) ∪ H '' L.val)) := by
  let Q := H.symm ∘ q
  have hPullDeck (t : ℝ) : Q (t + 1) = (g : SL(2, ℝ)) • Q t := by
    apply H.injective
    change H (H.symm (q (t + 1))) = H (g • H.symm (q t))
    rw [H.apply_symm_apply, hEquiv, H.apply_symm_apply, hDeck]
  have hPullEvents (t : ℝ) : Q t ∉ cutOpen Γ cut ↔ t ∈ range event := by
    rw [← hEvents t]
    constructor
    · intro hn
      rintro ⟨x, hx, he⟩
      exact hn (show H.symm (q t) ∈ cutOpen Γ cut from by rw [← he, H.symm_apply_apply]; exact hx)
    · intro hn hx
      exact hn ⟨Q t, hx, H.apply_symm_apply _⟩
  have hPullCross (i : ℤ) (L : LiftedWall Γ cut) (hL : Q (event i) ∈ L.val) :=
    hCross i L ⟨Q (event i), hL, H.apply_symm_apply _⟩
  obtain ⟨i, L, c, h₁, h₂, hLength, hImage, hFront, _⟩ :=
    exists_native_single_wall_return Γ cut hCut l Q (H.symm.continuous.comp hq) g hPullDeck
      fixedWall hFixed event hStrict hPeriodPos hPeriod hPullEvents hPullCross
      (ι := Empty) (fun i => nomatch i) (fun i => nomatch i) (fun i => nomatch i)
  have hChamber : q '' Ioo (event i) (event (i + 1)) ⊆ H '' componentRegion Γ cut c := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨Q t, hImage (mem_image_of_mem _ ht), H.apply_symm_apply _⟩
  have hWallFront : H '' L.val ⊆ frontier (H '' componentRegion Γ cut c) := by
    rw [← H.image_frontier]
    exact image_mono hFront
  refine ⟨i, L, c, ⟨Q (event i), h₁, H.apply_symm_apply _⟩,
    ⟨Q (event (i + 1)), h₂, H.apply_symm_apply _⟩, hLength, hChamber, hWallFront, ?_⟩
  intro j
  apply disjoint_left.mpr
  rintro _ hp ⟨x, hx, rfl⟩
  obtain hCurve | hWall := hx
  · exact disjoint_left.mp (hAvoidCurve j) hp
      (mem_image_of_mem _ (image_subset_range _ _ hCurve))
  · obtain ⟨y, hy, rfl⟩ := hWall
    exact disjoint_left.mp (hAvoidWalls j) hp
      (mem_image_of_mem _ (mem_image_of_mem H (mem_iUnion.mpr ⟨L, hy⟩)))


end WP.Spectral.RelativeGeodesic

end


/-! The original SL-quotient trace of a rendered Fermi reference rail
agrees with the walls of the singleton frozen PSL cut. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CoherentLift

namespace WP.Spectral.RelativeGeodesic

variable (Γ : SurfaceGroup) (cut : Fin 1 → PSLAxis Γ) (l : SL2Lift (Deck Γ))

local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

/-- A native wall of the singleton cut is a translate by an element of
the given original SL lift, with precisely the same underlying axis. -/
theorem exists_original_SL_axis_translate_of_singleton_wall
    (frame : SL(2, ℝ)) (hAxis : ∀ t, (cut 0).axis t = frame • fermiPoint 0 t)
    (L : LiftedWall Γ cut) :
    ∃ δ : l.group, L.val = (fun z : ℍ => δ • z) ''
      range (fun s : ℝ => frame • fermiPoint 0 s) := by
  obtain ⟨i, j, hJ⟩ := L.property
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  let δ := l.equivalence.symm j
  have hAction (z : ℍ) : (j : PSL2) • z = δ • z := by
    change (j : PSL2) • z = (δ : SL(2, ℝ)) • z
    simpa only [δ, MulEquiv.apply_symm_apply] using lift_action (Deck Γ) l δ z
  have hAxes : (cut 0).axis = fun s : ℝ => frame • fermiPoint 0 s := funext hAxis
  refine ⟨δ, hJ.trans ?_⟩
  rw [hAxes, (funext hAction : (fun z : ℍ => (j : PSL2) • z) = fun z => δ • z)]

/-- In the original SL orbit quotient, an actual rendered singleton wall
hit is exactly an intersection with the given physical rail in one
original native period. -/
theorem not_mem_rendered_singleton_cut_iff_fermiRail
    (frame : SL(2, ℝ)) (hAxis : ∀ t, (cut 0).axis t = frame • fermiPoint 0 t)
    (H : ℍ ≃ₜ ℍ) (hEquiv : ∀ (δ : l.group) z, H (δ • z) = δ • H z)
    (r : ℝ) (hRender : ∀ s, H (frame • fermiPoint 0 s) = frame • fermiPoint r s)
    (x : ℍ) :
    x ∉ H '' cutOpen Γ cut ↔
      π x ∈ (fun s : ℝ => π (frame • fermiPoint r s)) '' Icc 0 (cut 0).period := by
  let a := cut 0
  let k := l.equivalence.symm a.deck
  let rail (s : ℝ) : ℍ := frame • fermiPoint r s
  have hAxisDeck (s : ℝ) : k • (frame • fermiPoint 0 s) =
      frame • fermiPoint 0 (s + a.period) := by
    have h := lift_action (Deck Γ) l k (a.axis s)
    have hAct : (a.deck : PSL2) • a.axis s = k • a.axis s := by
      change (a.deck : PSL2) • a.axis s = (k : SL(2, ℝ)) • a.axis s
      simpa only [k, MulEquiv.apply_symm_apply] using h
    simpa only [a, hAxis] using hAct.symm.trans (a.translates s)
  have hProjPer : Function.Periodic (π ∘ rail) a.period := by
    intro s
    change π (frame • fermiPoint r (s + a.period)) = π (frame • fermiPoint r s)
    rw [← hRender, ← hAxisDeck, hEquiv, hRender]
    exact WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul l.group k _
  have hRepr (s : ℝ) : ∃ t ∈ Icc 0 a.period, π (rail s) = π (rail t) := by
    obtain ⟨t, n, ht, he⟩ := axis_parameter_period_reduction a.period s a.period_pos
    refine ⟨t, Ico_subset_Icc_self ht, ?_⟩
    rw [he]
    exact (hProjPer.int_mul n) t
  have hComp : x ∉ H '' cutOpen Γ cut ↔
      H.symm x ∈ ⋃ L : LiftedWall Γ cut, L.val := by
    rw [← preimage_downstairsCut_eq_liftedWalls]
    constructor
    · intro hn
      by_contra hz
      exact hn ⟨H.symm x, hz, H.apply_symm_apply x⟩
    · intro hz
      rintro ⟨y, hy, he⟩
      exact hy (by rwa [← he, H.symm_apply_apply] at hz)
  rw [hComp]
  constructor
  · intro hx
    obtain ⟨L, hL⟩ := mem_iUnion.mp hx
    obtain ⟨δ, he⟩ := exists_original_SL_axis_translate_of_singleton_wall Γ cut l frame hAxis L
    rw [he] at hL
    obtain ⟨z, ⟨s, rfl⟩, hs⟩ := hL
    have hX : x = δ • rail s := by
      rw [← H.apply_symm_apply x, ← hs, hEquiv, hRender]
    obtain ⟨t, ht, hPt⟩ := hRepr s
    refine ⟨t, ht, ?_⟩
    rw [hX, WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul]
    exact hPt.symm
  · rintro ⟨s, _, hs⟩
    obtain ⟨δ, hδ⟩ :=
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff l.group _ _).mp hs
    let j := l.equivalence δ
    let L : LiftedWall Γ cut := ⟨(fun z : ℍ => (j : PSL2) • z) '' range a.axis, 0, j, rfl⟩
    have hAct (z : ℍ) : (j : PSL2) • z = δ • z := lift_action (Deck Γ) l δ z
    have hBase : (j : PSL2) • a.axis s ∈ L.val := ⟨a.axis s, ⟨s, rfl⟩, rfl⟩
    have hLift : H ((j : PSL2) • a.axis s) = x := by
      rw [hAct, hEquiv, show a.axis s = frame • fermiPoint 0 s from hAxis s, hRender]
      exact hδ
    have hEq : (j : PSL2) • a.axis s = H.symm x :=
      (congrArg H.symm hLift).symm ▸ (H.symm_apply_apply _).symm
    exact mem_iUnion.mpr ⟨L, hEq ▸ hBase⟩


end WP.Spectral.RelativeGeodesic

end


/-! The singleton native cut of a simple hyperbolic original lift.
Its deck group and axis are exactly the actual original PSL images. -/

noncomputable section
set_option autoImplicit false

open Function Set
open scoped MatrixGroups UpperHalfPlane Pointwise
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

private theorem fermiPoint_zero_eq_axis (s : ℝ) : fermiPoint 0 s = WP.Geometry.HyperbolicModel.Axial.axis s := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> simp [fermiPoint, WP.Geometry.HyperbolicModel.Axial.axis]

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "Y" => WP.Geometry.HyperbolicModel.OrbitSurface l.group

/-- A simple original loop with a hyperbolic lifted endpoint supplies
the actual primitive native axis for the singleton cut. -/
theorem exists_native_singleton_cut_of_original_hyperbolic_lift
    (f : ClosedLoop Y) (hf : f.Simple)
    (q : C(unitInterval, ℍ)) (hq : ∀ t, π (q t) = f.map t)
    (γ : l.group) (hEnd : q 1 = (γ : SL(2, ℝ)) • q 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    ∃ a : PSLAxis Γ,
      a.deck = l.equivalence γ ∧
      a.period = translationLength (γ : SL(2, ℝ)) ∧
      (∀ s, a.axis s = conjugator γ hγ • fermiPoint 0 s) ∧
      IsSimpleCut Γ (fun _ : Fin 1 => a) := by
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hPrimitive := primitive_of_simple_hyperbolic_lift l.group f hf q hq γ hEnd hγ
  let a : PSLAxis Γ :=
    { deck := l.equivalence γ
      axis := hyperbolicAxis γ hγ
      isometry := isometry_hyperbolicAxis γ hγ
      period := translationLength γ
      period_pos := translationLength_pos γ hγ
      translates := fun s => (lift_action (Deck Γ) l γ _).trans (hyperbolicAxis_translates γ hγ s)
      primitive := by
        intro δ n hn he
        apply hPrimitive (l.equivalence.symm δ) n hn
        apply l.equivalence.injective
        rw [map_pow, MulEquiv.apply_symm_apply, he] }
  refine ⟨a, rfl, rfl, fun s => ?_, ?_⟩
  · rw [fermiPoint_zero_eq_axis]
    rfl
  · constructor
    · intro i s hs t ht he
      change projection Γ (hyperbolicAxis γ hγ s) = projection Γ (hyperbolicAxis γ hγ t) at he
      obtain ⟨δ, hδ⟩ := (projection_eq_iff Γ _ _).mp he
      let δ' := l.equivalence.symm δ
      have hx : (δ : PSL2) • hyperbolicAxis γ hγ s = (δ' : SL(2, ℝ)) • hyperbolicAxis γ hγ s := by
        simpa only [δ', MulEquiv.apply_symm_apply] using
          lift_action (Deck Γ) l δ' (hyperbolicAxis γ hγ s)
      have heπ : π (hyperbolicAxis γ hγ s) = π (hyperbolicAxis γ hγ t) :=
        (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff _ _ _).mpr ⟨δ', hx.symm.trans hδ⟩
      exact simple_hyperbolicAxis_injOn l.group f hf q hq γ hEnd hγ hs ht heπ
    · intro i j hij
      exact False.elim (hij (Subsingleton.elim _ _))

/-- The deck generator fixes its own lifted wall in the genuine
singleton native cut. -/
theorem singleton_axis_has_actual_fixed_wall (a : PSLAxis Γ) :
    ∃ L : LiftedWall Γ (fun _ : Fin 1 => a),
      L.val = range a.axis ∧ a.deck ∈ wallStabilizer Γ (fun _ : Fin 1 => a) L := by
  let cut : Fin 1 → PSLAxis Γ := fun _ => a
  let L : LiftedWall Γ cut := ⟨range a.axis, 0, 1, by simp [cut]⟩
  refine ⟨L, rfl, ?_⟩
  change a.deck • L.val = L.val
  change ((fun z : ℍ => (a.deck : PSL2) • z) '' range a.axis) = range a.axis
  ext x
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s + a.period, (a.translates s).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨a.axis (s - a.period), mem_range_self _, ?_⟩
    change (a.deck : PSL2) • a.axis (s - a.period) = a.axis s
    rw [a.translates, sub_add_cancel]


end WP.Spectral.RelativeGeodesic

end


/-! The first return of the actual original curve to one rendered
Fermi rail, from its true chronologically ordered projected crossings. -/

noncomputable section
set_option autoImplicit false

open Filter Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
local notation "Y" => WP.Geometry.HyperbolicModel.OrbitSurface l.group

/-- On the frozen native singleton cut, chronologically adjacent genuine
crossings of the original loop return to one lifted rendered rail. A
literal deck translate places both original feet on the same chosen
Fermi reference rail, with no intervening projected rail crossing. -/
theorem exists_original_return_of_ordered_fermi_crossings {ι : Type*}
    (f : ClosedLoop Y) (hf : f.Simple)
    (lift : C(unitInterval, ℍ)) (hLift : ∀ t, π (lift t) = f.map t)
    (γ : l.group) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : ℝ → ℍ) (hq : Continuous q) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (H : ℍ ≃ₜ ℍ) (hEquiv : ∀ (δ : l.group) x, H (δ • x) = δ • H x)
    {a b r₀ : ℝ} (hZero : 0 ∈ Ioo a b) (hR₀ : r₀ ∈ Ioo a b)
    (event : ℤ → ℝ) (hStrict : StrictMono event) {n : ℕ} (hn : 0 < n)
    (hPeriod : ∀ i, event (i + (n : ℤ)) = event i + 1)
    (placed : ι → ClosedLoop Y)
    (hAvoidOld : ∀ i, Disjoint (placed i).trace (π '' range q)) :
    let frame := conjugator γ hγ
    let p : ℝ → ℍ := fun s => frame • fermiPoint r₀ s
    let R (δ : l.group) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
    (∀ r s : ℝ, r ∈ Icc a b → r + r₀ ∈ Icc a b →
      H (frame • fermiPoint r s) = frame • fermiPoint (r + r₀) s) →
    (∀ δ, ContDiff ℝ 1 (R δ)) →
    (∀ δ t, R δ t = r₀ → deriv (R δ) t ≠ 0) →
    (∀ t, π (q t) ∈ (π ∘ p) '' Icc 0 (translationLength (γ : SL(2, ℝ))) ↔ t ∈ range event) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) →
    ∃ (i : ℤ) (δ : l.group) (s₁ s₂ : ℝ),
      event i < event (i + 1) ∧ event (i + 1) < event i + 1 ∧
      δ • q (event i) = p s₁ ∧ δ • q (event (i + 1)) = p s₂ ∧
      ∀ t ∈ Ioo (event i) (event (i + 1)), π (δ • q t) ∉ range (π ∘ p) := by
  let frame := conjugator γ hγ
  let p (s : ℝ) := frame • fermiPoint r₀ s
  let R (δ : l.group) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
  change (∀ r s : ℝ, r ∈ Icc a b → r + r₀ ∈ Icc a b →
      H (frame • fermiPoint r s) = frame • fermiPoint (r + r₀) s) →
    (∀ δ, ContDiff ℝ 1 (R δ)) →
    (∀ δ t, R δ t = r₀ → deriv (R δ) t ≠ 0) →
    (∀ t, π (q t) ∈ (π ∘ p) '' Icc 0 (translationLength (γ : SL(2, ℝ))) ↔ t ∈ range event) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) → _
  intro hTranslate hSmooth hDeriv hEvents hAvoidRail
  obtain ⟨axis, hAxisDeck, hAxisPeriod, hAxis, hSimpleCut⟩ :=
    exists_native_singleton_cut_of_original_hyperbolic_lift Γ l f hf lift hLift γ hEnd hγ
  let cut : Fin 1 → PSLAxis Γ := fun _ => axis
  obtain ⟨fixed, _, hFixed⟩ := singleton_axis_has_actual_fixed_wall Γ axis
  have hFixed' : l.equivalence γ ∈ wallStabilizer Γ cut fixed := hAxisDeck ▸ hFixed
  have hShiftZero : 0 + r₀ ∈ Icc a b := by
    simpa only [zero_add] using Ioo_subset_Icc_self hR₀
  have hRender (s : ℝ) : H (frame • fermiPoint 0 s) = p s := by
    simpa only [p, zero_add] using hTranslate 0 s (Ioo_subset_Icc_self hZero)
      hShiftZero
  have hPSLHits (x : ℍ) : x ∉ H '' cutOpen Γ cut ↔
      π x ∈ (π ∘ p) '' Icc 0 (translationLength (γ : SL(2, ℝ))) := by
    have hA : (cut 0).period = translationLength (γ : SL(2, ℝ)) := hAxisPeriod
    rw [← hA]
    exact not_mem_rendered_singleton_cut_iff_fermiRail Γ cut l frame hAxis H hEquiv r₀ hRender x
  have hNativeEvents (t : ℝ) : q t ∉ H '' cutOpen Γ cut ↔ t ∈ range event :=
    (hPSLHits (q t)).trans (hEvents t)
  have hRawFrame (δ : l.group) (x : ℍ) :
      (fermiFrameChart ((δ : SL(2, ℝ)) * frame) x).1 =
        (fermiFrameChart frame (δ⁻¹ • x)).1 := by
    change (fermiCoordinates ((((δ : SL(2, ℝ)) * frame)⁻¹) • x)).1 =
      (fermiCoordinates (frame⁻¹ • ((δ : SL(2, ℝ))⁻¹ • x))).1
    rw [mul_inv_rev, mul_smul]
  have hCross (i : ℤ) (L : LiftedWall Γ cut) (hHit : q (event i) ∈ H '' L.val) :
      ∃ S ∈ 𝓝 (event i), ∀ u ∈ S, u < event i → ∀ v ∈ S, event i < v →
        (wallValue Γ cut L (H.symm (q u)) < 0 ∧ 0 < wallValue Γ cut L (H.symm (q v))) ∨
        (0 < wallValue Γ cut L (H.symm (q u)) ∧ wallValue Γ cut L (H.symm (q v)) < 0) := by
    obtain ⟨δ, hL⟩ := exists_original_SL_axis_translate_of_singleton_wall Γ cut l frame hAxis L
    let frame' := (δ : SL(2, ℝ)) * frame
    have hL' : L.val = range (fun s : ℝ => frame' • fermiPoint 0 s) := by
      rw [hL, ← range_comp]
      congr 1
      funext s
      change (δ : SL(2, ℝ)) • (frame • fermiPoint 0 s) = ((δ : SL(2, ℝ)) * frame) • fermiPoint 0 s
      rw [mul_smul]
    have hT' (r s : ℝ) (hr : r ∈ Icc a b) (hR : r + r₀ ∈ Icc a b) :
        H (frame' • fermiPoint r s) = frame' • fermiPoint (r + r₀) s := by
      change H (((δ : SL(2, ℝ)) * frame) • fermiPoint r s) = _
      rw [mul_smul]
      change H (δ • (frame • fermiPoint r s)) = _
      rw [hEquiv, hTranslate r s hr hR]
      change (δ : SL(2, ℝ)) • (frame • fermiPoint (r + r₀) s) = _
      rw [show frame' = (δ : SL(2, ℝ)) * frame from rfl, mul_smul]
    have hRaw : (fun t : ℝ => (fermiFrameChart frame' (q t)).1) = R δ⁻¹ :=
      funext fun t => hRawFrame δ (q t)
    have hValue : R δ⁻¹ (event i) = r₀ := by
      obtain ⟨x, hx, hEq⟩ := hHit
      rw [hL'] at hx
      obtain ⟨s, rfl⟩ := hx
      have hRoot := hT' 0 s (Ioo_subset_Icc_self hZero)
        hShiftZero
      rw [zero_add] at hRoot
      rw [← hRaw]
      change (fermiFrameChart frame' (q (event i))).1 = _
      rw [← hEq, hRoot, fermiFrameChart_apply_fermiPoint]
    apply exists_fermiRail_wall_crossing_germ Γ cut L frame' hL' H hZero hR₀ hT' q hq _ hHit
    · rw [hRaw]
      exact hSmooth _
    · rw [hRaw]
      exact hDeriv _ _ hValue
  have hAvoidWalls (i : ι) : Disjoint (placed i).trace
      (π '' (H '' ⋃ L : LiftedWall Γ cut, L.val)) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨L, hzL⟩ := mem_iUnion.mp hz
    have hMiss : H z ∉ H '' cutOpen Γ cut := by
      rintro ⟨w, hw, he⟩
      have hzCut : z ∈ cutOpen Γ cut := H.injective he ▸ hw
      exact (mem_cutOpen_iff_wallValue Γ cut z).mp hzCut L ((wallValue_eq_zero_iff Γ cut L z).mpr hzL)
    exact disjoint_left.mp (hAvoidRail i) hx (image_subset_range _ _ ((hPSLHits (H z)).mp hMiss))
  obtain ⟨i, L, c, h₁, h₂, hLen, hChamber, _, _⟩ :=
    exists_rendered_single_wall_return Γ cut hSimpleCut l H hEquiv q hq γ hDeck
      fixed hFixed' event hStrict hn hPeriod hNativeEvents hCross placed hAvoidOld hAvoidWalls
  obtain ⟨δ, hLW⟩ := exists_original_SL_axis_translate_of_singleton_wall Γ cut l frame hAxis L
  have hEndpoint {x : ℍ} (hx : x ∈ H '' L.val) : ∃ s : ℝ, δ⁻¹ • x = p s := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hLW] at hz
    obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hz
    exact ⟨s, by rw [hEquiv, hRender, inv_smul_smul]⟩
  obtain ⟨s₁, hs₁⟩ := hEndpoint h₁
  obtain ⟨s₂, hs₂⟩ := hEndpoint h₂
  have hProjPeriodic : Function.Periodic (π ∘ p) (translationLength (γ : SL(2, ℝ))) := by
    intro t
    rw [← hAxisPeriod]
    change π (p (t + axis.period)) = π (p t)
    have hAx : γ • (frame • fermiPoint 0 t) = frame • fermiPoint 0 (t + axis.period) := by
      rw [← hAxis t, ← hAxis (t + axis.period)]
      have he : (axis.deck : PSL2) • axis.axis t = (γ : SL(2, ℝ)) • axis.axis t := by
        rw [hAxisDeck]
        exact lift_action (Deck Γ) l γ (axis.axis t)
      exact he.symm.trans (axis.translates t)
    rw [← hRender, ← hAx, hEquiv, hRender, WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul]
  refine ⟨i, δ⁻¹, s₁, s₂, hStrict (by omega), hLen, hs₁, hs₂, ?_⟩
  intro t ht hHit
  have hT : q t ∈ H '' cutOpen Γ cut := by
    obtain ⟨z, hz, he⟩ := hChamber (mem_image_of_mem q ht)
    exact ⟨z, hz.1, he⟩
  obtain ⟨s, hs⟩ := hHit
  obtain ⟨v, k, hv, hV⟩ := axis_parameter_period_reduction
    (translationLength (γ : SL(2, ℝ))) s (translationLength_pos γ hγ)
  have hPt : π (p s) = π (p v) := by
    rw [hV]
    exact (hProjPeriodic.int_mul k) v
  exact (hPSLHits (q t)).mpr
    ⟨v, Ico_subset_Icc_self hv, hPt.symm.trans
      (hs.trans (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul l.group δ⁻¹ (q t)))⟩ hT


end WP.Spectral.RelativeGeodesic

end


/-! The actual SL stabilizer of a cut component has its own native
surface group, with exactly the original real matrix representatives. -/

noncomputable section
set_option autoImplicit false

open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

namespace WP.Spectral.RelativeGeodesic

/-- Every matrix subgroup of the original coherent lift is itself a
coherent lift of an ordinary surface group. The projected subgroup is
its exact original PSL image. -/
theorem exists_surface_group_with_original_coherent_subgroup
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (D : Subgroup SL(2, ℝ)) (hD : D ≤ l.group) :
    ∃ (Γ' : SurfaceGroup) (l' : SL2Lift (Deck Γ')),
      l'.group = D ∧
      Deck Γ' = D.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) := by
  let proj : D →* PSL2 := (Deck Γ).subtype.comp
    (l.equivalence.toMonoidHom.comp (Subgroup.inclusion hD))
  have hProj (a : D) : proj a = (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) :=
    (l.projects (Subgroup.inclusion hD a)).symm
  have hInjective : Function.Injective proj :=
    Subtype.val_injective.comp (l.equivalence.injective.comp (Subgroup.inclusion_injective hD))
  let H := proj.range
  have hH : H ≤ Deck Γ := by
    rintro _ ⟨a, rfl⟩
    exact (l.equivalence (Subgroup.inclusion hD a)).property
  let hDisc : DiscreteTopology H := DiscreteTopology.of_subset Γ.property.1 hH
  have hT : TorsionFree H := by
    intro a m hm hp
    let e := Subgroup.inclusion hH
    apply (Subgroup.inclusion_injective hH)
    exact Γ.property.2 (e a) m hm (by rw [← map_pow, hp, map_one])
  let Γ' : SurfaceGroup :=
    ⟨⟨⟨H, Subgroup.isClosed_of_discreteTopology⟩⟩, hDisc, hT⟩
  let l' : SL2Lift (Deck Γ') :=
    ⟨D, MonoidHom.ofInjective hInjective, fun a => (hProj a).symm⟩
  refine ⟨Γ', l', rfl, ?_⟩
  ext x
  change x ∈ H ↔ _
  constructor
  · rintro ⟨a, rfl⟩
    exact Subgroup.mem_map.mpr ⟨a, a.property, (hProj a).symm⟩
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨⟨a, ha⟩, hProj ⟨a, ha⟩⟩


end WP.Spectral.RelativeGeodesic

end
