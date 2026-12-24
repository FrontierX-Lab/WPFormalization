import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSplitFaceCut
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualRootCycle

/-! The recovered diagonal edges together with the original rooted
edge to the new point form a connected graph on the actual vertices. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u v
variable {V : Type u} {A : Type v} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
variable (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)

local notation "DD" => RepointedDescendingDart c r
local notation "S" => c.dualNext p r

private def high (d : DD) : Option V := c.dartVertex d.val
private def low (d : DD) : Option V := c.dartVertex (dartFlip d.val)

/-- The actual red diagonals, plus the single original edge arriving
at the newly distinguished vertex. -/
def repointedDiagonalRootGraph (root : DD) : SimpleGraph (Option V) :=
  .fromRel fun x y => (∃ d : DD, x = high c r d ∧
    y = high c r (c.repointedDiagonalFlip p r d)) ∨
      (x = high c r root ∧ y = low c r root)

include hN hV in
/-- Every real dual crossing eventually reaches a chosen member of
the new distinguished vertex's boundary. -/
theorem dualNext_reaches_same_root_dart (root : DD) (hRoot : low c r root = r) (d : DD) :
    ∃ k, ((S)^[k]) d = root := by
  obtain ⟨k,hk⟩ := c.dualNext_reaches_point p r m hN hV d
  obtain ⟨j,hj⟩ := c.dualNext_point_cycle p r m hN hV (((S)^[k]) d) root hk hRoot
  refine ⟨j+k,?_⟩
  rwa [Function.iterate_add_apply]

/-- The least number of iterations needed to reach the given root. -/
def firstHitDepth {D : Type*} (f : D → D) (root : D)
    (h : ∀ d, ∃ k, (f^[k]) d = root) (d : D) : ℕ := by
  classical
  exact Nat.find (h d)

theorem firstHitDepth_spec {D : Type*} (f : D → D) (root : D)
    (h : ∀ d, ∃ k, (f^[k]) d = root) (d : D) :
    (f^[firstHitDepth f root h d]) d = root := by
  classical
  exact Nat.find_spec (h d)

/-- The least number of iterations to the root decreases by one
along any step starting outside the root. -/
theorem firstHitDepth_step_eq {D : Type*} (f : D → D) (root : D)
    (h : ∀ d, ∃ k, (f^[k]) d = root) (d : D) (hn : d ≠ root) :
    firstHitDepth f root h (f d) + 1 = firstHitDepth f root h d := by
  classical
  change Nat.find (h (f d)) + 1 = Nat.find (h d)
  have hPos : 0 < Nat.find (h d) := by
    by_contra hz
    have he : Nat.find (h d) = 0 := Nat.eq_zero_of_not_pos hz
    have hr := Nat.find_spec (h d)
    rw [he] at hr
    exact hn hr
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hPos.ne'
  have hFirst := Nat.find_spec (h d)
  have hNext := Nat.find_spec (h (f d))
  rw [hk,Function.iterate_succ_apply] at hFirst
  have hu := Nat.find_min' (h (f d)) hFirst
  have hLower : Nat.find (h d) ≤ Nat.find (h (f d)) + 1 := by
    apply Nat.find_min'
    rwa [Function.iterate_succ_apply]
  omega

include hN hV in
private theorem repointedDiagonals_cut_const
    (root : DD) (hRoot : low c r root = r) (colour : Option V → A)
    (hRootEdge : colour (high c r root) = colour (low c r root))
    (hDiag : ∀ d : DD, colour (high c r d) = colour (high c r (c.repointedDiagonalFlip p r d))) :
    ∀ d : DD, colour (high c r d) = colour (low c r d) := by
  classical
  intro d
  by_contra hCut
  let hReach := dualNext_reaches_same_root_dart c p r m hN hV root hRoot
  let depth := firstHitDepth (S) root hReach
  let cuts : Finset DD := Finset.univ.filter
    (fun x => colour (high c r x) ≠ colour (low c r x))
  let depths := cuts.image depth
  have hd : d ∈ cuts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCut⟩
  have hNonempty : depths.Nonempty := ⟨depth d,Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩
  obtain ⟨a,ha,hDeep⟩ := Finset.mem_image.mp (Finset.max'_mem depths hNonempty)
  obtain ⟨x,hx,hCross⟩ :=
    c.dualNext_cut_incoming p r colour a (hDiag a) (Finset.mem_filter.mp ha).2
  have hNeither : x ≠ root := by
    rintro rfl
    exact hCross hRootEdge
  have hh := firstHitDepth_step_eq (S) root hReach x hNeither
  change depth ((S) x) + 1 = depth x at hh
  rw [hx,hDeep] at hh
  have hMax : depth x ≤ depths.max' hNonempty :=
    Finset.le_max' depths _ (Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hCross⟩,rfl⟩)
  omega

private theorem actualSuccessorGraph_connected : c.contour.successorGraph.Connected := by
  have hr (x : Option V) : c.contour.successorGraph.Reachable x none := by
    cases x with
    | none => exact SimpleGraph.Reachable.refl _
    | some v =>
      apply SimpleGraph.Reachable.of_dist_ne_zero
      intro h
      have hDist := c.contour.successorGraph_dist_point v
      have hMin := c.contour.minimum_le v
      rw [h,Nat.cast_zero] at hDist
      omega
  exact ⟨fun x y => (hr x).trans (hr y).symm⟩

include hN hV in
/-- Keeping every recovered diagonal and the actual newly pointed root
edge leaves a connected graph. A deepest crossing in any putative cut
would force a still deeper original dual crossing. -/
theorem repointedDiagonalRootGraph_connected (root : DD) (hRoot : low c r root = r) :
    (repointedDiagonalRootGraph c p r root).Connected := by
  let H := repointedDiagonalRootGraph c p r root
  refine ⟨?_⟩
  intro a b
  let colour := fun x => H.Reachable a x
  have hSame (x y : Option V) (h :
      (∃ d : DD, x = high c r d ∧ y = high c r (c.repointedDiagonalFlip p r d)) ∨
        (x = high c r root ∧ y = low c r root)) : colour x = colour y := by
    by_cases he : x = y
    · rw [he]
    · have hAdj : H.Adj x y := ⟨he,Or.inl h⟩
      exact propext ⟨fun hx => hx.trans hAdj.reachable,
        fun hy => hy.trans hAdj.symm.reachable⟩
  have hRootEdge := hSame (high c r root) (low c r root) (Or.inr ⟨rfl,rfl⟩)
  have hDiag (d : DD) := hSame (high c r d)
    (high c r (c.repointedDiagonalFlip p r d)) (Or.inl ⟨d,rfl,rfl⟩)
  have hAll := repointedDiagonals_cut_const c p r m hN hV root hRoot colour hRootEdge hDiag
  have hBlack (x y : Option V) (h : c.contour.successorGraph.Adj x y) :
      colour x = colour y := by
    obtain ⟨d,hd,he⟩ := (c.adjacent_iff_exists_dart x y).mp h
    rcases c.repointed_distance_step r x y h with hDown | hUp
    · let e : DD := ⟨d,by simpa only [repointedDescends,hd,he] using hDown⟩
      simpa only [e,high,low,hd,he] using hAll e
    · have hFlip : dartFlip (dartFlip d) = d := (dartFlip : Equiv.Perm (Dart n)).left_inv d
      let e : DD := ⟨dartFlip d,by simpa only [repointedDescends,hFlip,hd,he] using hUp⟩
      simpa only [e,high,low,hFlip,hd,he] using (hAll e).symm
  have hReach (x y : Option V) (w : c.contour.successorGraph.Walk x y) :
      colour x = colour y := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hBlack _ _ h).trans ih
  obtain ⟨w⟩ := (actualSuccessorGraph_connected c) a b
  exact (hReach a b w).mp (SimpleGraph.Reachable.refl _)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
