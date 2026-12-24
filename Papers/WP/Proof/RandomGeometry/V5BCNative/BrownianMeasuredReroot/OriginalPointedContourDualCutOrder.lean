import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourSplitFacePermutation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedTreeConnectivity

/-! Each original black edge away from the new distinguished point
defines a cut of the actual split faces. The cut changes precisely at
its two black incidences in the contracted rotation. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

section FirstHit

variable {A : Type*} (T : A → A) (root : A) (reach : ∀ x, ∃ k, (T^[k]) x = root)

private abbrev hitDepth (x : A) : ℕ := firstHitDepth T root reach x

private theorem hitDepth_root : hitDepth T root reach root = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (reach root) rfl)

private theorem hitDepth_pos (x : A) (hx : x ≠ root) : 0 < hitDepth T root reach x := by
  classical
  by_contra h
  have hz : hitDepth T root reach x = 0 := Nat.eq_zero_of_not_pos h
  have hr : (T^[hitDepth T root reach x]) x = root := Nat.find_spec (reach x)
  rw [hz] at hr
  exact hx hr

private theorem hitDepth_next (x : A) (hx : x ≠ root) :
    hitDepth T root reach (T x) + 1 = hitDepth T root reach x :=
  firstHitDepth_step_eq T root reach x hx

private theorem hitDepth_iterate (x : A) (k : ℕ) (hk : k ≤ hitDepth T root reach x) :
    hitDepth T root reach ((T^[k]) x) + k = hitDepth T root reach x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have he : (T^[k]) x ≠ root := by
      intro hEq
      rw [hEq,hitDepth_root] at h
      omega
    rw [Function.iterate_succ_apply']
    have hStep := hitDepth_next T root reach _ he
    omega

private def beforeRoot (d x : A) : Prop :=
  ∃ k < hitDepth T root reach x, (T^[k]) x = d

private theorem beforeRoot_at_target (d : A) (hd : d ≠ root) :
    beforeRoot T root reach d d :=
  ⟨0,hitDepth_pos T root reach d hd,rfl⟩

private theorem beforeRoot_not_after_target (d : A) (hd : d ≠ root) :
    ¬ beforeRoot T root reach d (T d) := by
  rintro ⟨k,hk,he⟩
  have h := hitDepth_iterate T root reach (T d) k hk.le
  have hStep := hitDepth_next T root reach d hd
  rw [he] at h
  omega

private theorem beforeRoot_step (d x : A) (hd : x ≠ d) (hx : x ≠ root) :
    beforeRoot T root reach d x ↔ beforeRoot T root reach d (T x) := by
  have hDepth := hitDepth_next T root reach x hx
  constructor
  · rintro ⟨k,hk,he⟩
    cases k with
    | zero => exact (hd he).elim
    | succ k =>
      refine ⟨k,by omega,?_⟩
      rwa [Function.iterate_succ_apply] at he
  · rintro ⟨k,hk,he⟩
    refine ⟨k+1,by omega,?_⟩
    rwa [Function.iterate_succ_apply]

end FirstHit

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2*m) (hV : Nat.card V = m+1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "Dual" => c.dualNext p r
local notation "Contraction" => c.diagonalContractionRotation p r
local notation "Owner" => c.splitFaceOwner p r
local notation "ReachRoot" => c.dualNext_reaches_same_root_dart p r m hN hV root hRoot

/-- The genuine side of a black dart away from the distinguished point
for the cut through the selected black edge. -/
def splitDualCut (d : DD) (x : D) : Prop :=
  beforeRoot (Dual) root (ReachRoot) d (Owner x)

private theorem dualLow_iterates_le (x : DD) (k : ℕ) :
    c.dualLow r (((Dual)^[k]) x) ≤ c.dualLow r x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (c.dualNext_low_and_rotation p r _).1.trans ih

private theorem not_cut_if_low_zero (d x : DD) (hD : 0 < c.dualLow r d)
    (hZero : c.dualLow r x = 0) :
    ¬ beforeRoot (Dual) root (ReachRoot) d x := by
  rintro ⟨k,_,he⟩
  have hLow := dualLow_iterates_le c p r x k
  rw [he,hZero] at hLow
  omega

include hRoot in
private theorem root_dualLow : c.dualLow r root = 0 := by
  rw [dualLow,hRoot,SimpleGraph.dist_self]

/-- If the selected black edge goes to an actual non-point vertex, its
high dart is on the away side while its low dart is on the root side. -/
theorem splitDualCut_selected (d : DD) (hD : 0 < c.dualLow r d) :
    c.splitDualCut p r m hN hV root hRoot d d.val ∧
      ¬ c.splitDualCut p r m hN hV root hRoot d (dartFlip d.val) := by
  have hd : d ≠ root := by
    intro h
    rw [h,root_dualLow c r root hRoot] at hD
    omega
  unfold splitDualCut
  rw [c.splitFaceOwner_of_descending,c.splitFaceOwner_flip_descending]
  exact ⟨beforeRoot_at_target (Dual) root (ReachRoot) d hd,
    beforeRoot_not_after_target (Dual) root (ReachRoot) d hd⟩

theorem splitDualCut_selected_of_ne_root (d : DD) (hd : d ≠ root) :
    c.splitDualCut p r m hN hV root hRoot d d.val ∧
      ¬ c.splitDualCut p r m hN hV root hRoot d (dartFlip d.val) := by
  unfold splitDualCut
  rw [c.splitFaceOwner_of_descending,c.splitFaceOwner_flip_descending]
  exact ⟨beforeRoot_at_target (Dual) root (ReachRoot) d hd,
    beforeRoot_not_after_target (Dual) root (ReachRoot) d hd⟩

/-- On the genuine distinguished orbit, all other split-face states
are encountered before the first return to the fixed root state. -/
theorem splitDualCut_root_marker (d : DD) (hd : d ≠ root)
    (hD : c.dartVertex (dartFlip d.val) = r) :
    (¬ c.splitDualCut p r m hN hV root hRoot d root.val) ∧
      c.splitDualCut p r m hN hV root hRoot d (dartFlip root.val) := by
  classical
  let x := (Dual) root
  let k := hitDepth (Dual) root (ReachRoot) x
  have hx : (((Dual)^[k]) x) = root := firstHitDepth_spec (Dual) root (ReachRoot) x
  have hLoop : Function.IsPeriodicPt (Dual) (k+1) x := by
    change (((Dual)^[k+1]) x) = x
    rw [Function.iterate_succ_apply',hx]
  have hLow := root_dualLow c r root hRoot
  have hStep := c.dualNext_low_and_rotation p r root
  have hLe : c.dualLow r x ≤ c.dualLow r root := hStep.1
  have hLow' : c.dualLow r x = c.dualLow r root := by omega
  have hDart := hStep.2 hLow'
  have hNextRoot : c.dartVertex (dartFlip x.val) = r := by
    rw [hDart]
    have h := c.vertexRotation_preserves_vertex p ((c.vertexRotation p).symm (dartFlip root.val))
    rw [Equiv.apply_symm_apply,hRoot] at h
    exact h.symm
  obtain ⟨j,hj⟩ := c.dualNext_point_cycle p r m hN hV x d hNextRoot hD
  have hJ := (hLoop.iterate_mod_apply j).trans hj
  have hjle := Nat.mod_lt j (Nat.succ_pos k)
  have hj' : j % (k+1) < k := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hjle) with h | h
    · exact h
    · rw [h,hx] at hJ
      exact (hd hJ.symm).elim
  unfold splitDualCut
  rw [c.splitFaceOwner_of_descending,c.splitFaceOwner_flip_descending]
  refine ⟨?_,⟨j % (k+1),hj',hJ⟩⟩
  rintro ⟨j,hj,_⟩
  rw [hitDepth_root] at hj
  omega

theorem splitDualCut_flip_of_other_descending (d x : DD)
    (hD : 0 < c.dualLow r d) (hx : x ≠ d) :
    c.splitDualCut p r m hN hV root hRoot d x.val ↔
      c.splitDualCut p r m hN hV root hRoot d (dartFlip x.val) := by
  unfold splitDualCut
  rw [c.splitFaceOwner_of_descending,c.splitFaceOwner_flip_descending]
  by_cases he : x = root
  · subst x
    have h0 := root_dualLow c r root hRoot
    have hNext := (c.dualNext_low_and_rotation p r root).1
    have h0' : c.dualLow r ((Dual) root) = 0 := by omega
    exact iff_of_false (not_cut_if_low_zero c p r m hN hV root hRoot d root hD h0)
      (not_cut_if_low_zero c p r m hN hV root hRoot d _ hD h0')
  · exact beforeRoot_step (Dual) root (ReachRoot) d x hx he

private theorem splitDualCut_flip_of_other (d : DD) (x : D)
    (hD : 0 < c.dualLow r d) (hX : x ≠ d.val) (hX' : x ≠ dartFlip d.val) :
    c.splitDualCut p r m hN hV root hRoot d x ↔
      c.splitDualCut p r m hN hV root hRoot d (dartFlip x) := by
  classical
  have hFlip : dartFlip (dartFlip x) = x := (dartFlip : Equiv.Perm D).left_inv x
  by_cases h : c.repointedDescends r x
  · exact splitDualCut_flip_of_other_descending c p r m hN hV root hRoot d ⟨x,h⟩ hD
      (fun he => hX (congrArg Subtype.val he))
  · have hStep := c.repointed_distance_step r _ _
      ((c.adjacent_iff_exists_dart _ _).mpr ⟨x,rfl,rfl⟩)
    have h' : c.repointedDescends r (dartFlip x) := by
      unfold repointedDescends at h ⊢
      rw [hFlip]
      exact hStep.resolve_left h
    have hn : (⟨dartFlip x,h'⟩ : DD) ≠ d := by
      intro he
      apply hX'
      have h'' := congrArg (fun a : DD => dartFlip a.val) he
      rwa [hFlip] at h''
    have he := splitDualCut_flip_of_other_descending c p r m hN hV root hRoot d ⟨dartFlip x,h'⟩ hD hn
    change c.splitDualCut p r m hN hV root hRoot d (dartFlip x) ↔
      c.splitDualCut p r m hN hV root hRoot d (dartFlip (dartFlip x)) at he
    rw [hFlip] at he
    exact he.symm

theorem splitDualCut_contractedRotation_iff_flip (d : DD) (x : D) :
    c.splitDualCut p r m hN hV root hRoot d (Contraction x) ↔
      c.splitDualCut p r m hN hV root hRoot d (dartFlip x) := by
  let F := c.splitFacePermutation p r
  have hStep : F (dartFlip x) = Contraction x := by
    change Contraction (dartFlip (dartFlip x)) = Contraction x
    rw [show dartFlip (dartFlip x) = x from (dartFlip : Equiv.Perm D).left_inv x]
  have he := (c.splitFace_sameCycle_iff_owner p r (dartFlip x) (F (dartFlip x))).mp
    (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl F _))
  rw [hStep] at he
  unfold splitDualCut
  rw [←he]

/-- The true contracted rotation crosses the selected black cut only
at that edge's two exact incidences. -/
theorem splitDualCut_contractedRotation_of_other (d : DD) (x : D)
    (hD : 0 < c.dualLow r d) (hX : x ≠ d.val) (hX' : x ≠ dartFlip d.val) :
    c.splitDualCut p r m hN hV root hRoot d (Contraction x) ↔
      c.splitDualCut p r m hN hV root hRoot d x :=
  (c.splitDualCut_contractedRotation_iff_flip p r m hN hV root hRoot d x).trans
    (splitDualCut_flip_of_other c p r m hN hV root hRoot d x hD hX hX').symm

/-- Every dart incident from the new pointed vertex is on the root
side of a cut through an edge ending away from it. -/
theorem splitDualCut_not_at_point (d : DD) (x : D)
    (hD : 0 < c.dualLow r d) (hx : c.dartVertex x = r) :
    ¬ c.splitDualCut p r m hN hV root hRoot d x := by
  have hFlip : dartFlip (dartFlip x) = x := (dartFlip : Equiv.Perm D).left_inv x
  have hAdj := (c.adjacent_iff_exists_dart _ _).mpr ⟨x,rfl,rfl⟩
  have hOne : c.contour.successorGraph.dist (c.dartVertex (dartFlip x)) r = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (hx ▸ hAdj.symm)
  let y : DD := ⟨dartFlip x,by simp [repointedDescends,hFlip,hx,hOne,SimpleGraph.dist_self]⟩
  have hY : dartFlip y.val = x := hFlip
  have hy₀ : c.dualLow r y = 0 := by rw [dualLow,hY,hx,SimpleGraph.dist_self]
  have hLe := (c.dualNext_low_and_rotation p r y).1
  have hy₀' : c.dualLow r ((Dual) y) = 0 := by omega
  unfold splitDualCut
  rw [←hY,c.splitFaceOwner_flip_descending]
  exact not_cut_if_low_zero c p r m hN hV root hRoot d _ hD hy₀'

/-- A cut through a second edge incident to the point can change
only at that edge or the fixed root edge, with their exact incidences. -/
theorem splitDualCut_contractedRotation_of_away_from_markers (d : DD) (x : D)
    (hX : x ≠ d.val) (hX' : x ≠ dartFlip d.val)
    (hR : x ≠ root.val) (hR' : x ≠ dartFlip root.val) :
    c.splitDualCut p r m hN hV root hRoot d (Contraction x) ↔
      c.splitDualCut p r m hN hV root hRoot d x := by
  have hStep (y : DD) (hy : y ≠ d) (hy' : y ≠ root) :
      c.splitDualCut p r m hN hV root hRoot d y.val ↔
        c.splitDualCut p r m hN hV root hRoot d (dartFlip y.val) := by
    unfold splitDualCut
    rw [c.splitFaceOwner_of_descending,c.splitFaceOwner_flip_descending]
    exact beforeRoot_step (Dual) root (ReachRoot) d y hy hy'
  have hCut := c.splitDualCut_contractedRotation_iff_flip p r m hN hV root hRoot d x
  refine hCut.trans ?_
  classical
  have hFlip : dartFlip (dartFlip x) = x := (dartFlip : Equiv.Perm D).left_inv x
  by_cases h : c.repointedDescends r x
  · exact (hStep ⟨x,h⟩ (fun he => hX (congrArg Subtype.val he))
      (fun he => hR (congrArg Subtype.val he))).symm
  · have hDistance := c.repointed_distance_step r _ _
      ((c.adjacent_iff_exists_dart _ _).mpr ⟨x,rfl,rfl⟩)
    have h' : c.repointedDescends r (dartFlip x) := by
      unfold repointedDescends at h ⊢
      rw [hFlip]
      exact hDistance.resolve_left h
    have hNe (a : DD) (ha : x ≠ dartFlip a.val) :
        (⟨dartFlip x,h'⟩ : DD) ≠ a := by
      intro he
      apply ha
      have h'' := congrArg (fun b : DD => dartFlip b.val) he
      rwa [hFlip] at h''
    have hEq := hStep ⟨dartFlip x,h'⟩ (hNe d hX') (hNe root hR')
    change c.splitDualCut p r m hN hV root hRoot d (dartFlip x) ↔
      c.splitDualCut p r m hN hV root hRoot d (dartFlip (dartFlip x)) at hEq
    rwa [hFlip] at hEq

/-- Exact number of dual steps to the chosen point on the root cycle. -/
def splitDualDepth (x : DD) : ℕ := hitDepth (Dual) root (ReachRoot) x

@[simp] theorem splitDualDepth_root : c.splitDualDepth p r m hN hV root hRoot root = 0 :=
  hitDepth_root (Dual) root (ReachRoot)

theorem splitDualDepth_next (x : DD) (hx : x ≠ root) :
    c.splitDualDepth p r m hN hV root hRoot ((Dual) x) + 1 =
      c.splitDualDepth p r m hN hV root hRoot x :=
  hitDepth_next (Dual) root (ReachRoot) x hx

private theorem dualNext_injective_at_low_zero (x y : DD)
    (hx : c.dualLow r x = 0) (hy : c.dualLow r y = 0)
    (he : (Dual) x = (Dual) y) : x = y := by
  have hx' := c.dualNext_low_and_rotation p r x
  have hy' := c.dualNext_low_and_rotation p r y
  have hX : c.dualLow r ((Dual) x) ≤ c.dualLow r x := hx'.1
  have hY : c.dualLow r ((Dual) y) ≤ c.dualLow r y := hy'.1
  have hRot := (hx'.2 (by omega)).symm.trans
    ((congrArg (fun a : DD => dartFlip a.val) he).trans (hy'.2 (by omega)))
  exact Subtype.ext ((dartFlip : Equiv.Perm D).injective
    ((c.vertexRotation p).symm.injective hRot))

private theorem splitDualDepth_inj_low_zero (x y : DD)
    (hx : c.dualLow r x = 0) (hy : c.dualLow r y = 0)
    (he : c.splitDualDepth p r m hN hV root hRoot x =
      c.splitDualDepth p r m hN hV root hRoot y) : x = y := by
  classical
  let k := c.splitDualDepth p r m hN hV root hRoot x
  have hX : (((Dual)^[k]) x) = root := firstHitDepth_spec (Dual) root (ReachRoot) x
  have hY : (((Dual)^[k]) y) = root := by
    change (((Dual)^[c.splitDualDepth p r m hN hV root hRoot x]) y) = root
    rw [he]
    exact firstHitDepth_spec (Dual) root (ReachRoot) y
  have hAll (k : ℕ) (x y : DD) (hx : c.dualLow r x = 0)
      (hy : c.dualLow r y = 0) (he : ((Dual)^[k]) x = ((Dual)^[k]) y) : x = y := by
    induction k generalizing x y with
    | zero => exact he
    | succ k ih =>
      have hX : c.dualLow r ((Dual) x) ≤ c.dualLow r x :=
        (c.dualNext_low_and_rotation p r x).1
      have hY : c.dualLow r ((Dual) y) ≤ c.dualLow r y :=
        (c.dualNext_low_and_rotation p r y).1
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply] at he
      exact dualNext_injective_at_low_zero c p r x y hx hy
        (ih _ _ (by omega) (by omega) he)
  exact hAll k x y hx hy (hX.trans hY.symm)

/-- On the genuine new-point orbit, the selected cut is exactly the
terminal interval of the root-depth ordering. -/
theorem splitDualCut_root_index_iff_depth (d x : DD) (hd : d ≠ root)
    (hD : c.dualLow r d = 0) (hX : c.dualLow r x = 0) :
    c.splitDualCut p r m hN hV root hRoot d x.val ↔
      c.splitDualDepth p r m hN hV root hRoot d ≤ c.splitDualDepth p r m hN hV root hRoot x := by
  unfold splitDualCut
  rw [c.splitFaceOwner_of_descending]
  constructor
  · rintro ⟨k,hk,he⟩
    have h := hitDepth_iterate (Dual) root (ReachRoot) x k hk.le
    rw [he] at h
    exact Nat.le.intro h
  · intro h
    let dx := c.splitDualDepth p r m hN hV root hRoot x
    let dd := c.splitDualDepth p r m hN hV root hRoot d
    let k := dx-dd
    have hPos : 0 < dd := hitDepth_pos (Dual) root (ReachRoot) d hd
    have hk : k < dx := by omega
    let y := (((Dual)^[k]) x)
    have hy := hitDepth_iterate (Dual) root (ReachRoot) x k hk.le
    have hY : c.dualLow r y = 0 := by
      have hLe := dualLow_iterates_le c p r x k
      change c.dualLow r y ≤ c.dualLow r x at hLe
      omega
    have hEq : c.splitDualDepth p r m hN hV root hRoot y = dd := by
      change c.splitDualDepth p r m hN hV root hRoot y + k = dx at hy
      omega
    exact ⟨k,hk,splitDualDepth_inj_low_zero c p r m hN hV root hRoot y d hY hD hEq⟩

/-- The dual successor of the chosen root is the last incidence in
the linear order of the actual new point's orbit. -/
theorem splitDualDepth_point_le_root_next (x : DD) (hX : c.dartVertex (dartFlip x.val) = r) :
    c.splitDualDepth p r m hN hV root hRoot x ≤
      c.splitDualDepth p r m hN hV root hRoot ((Dual) root) := by
  by_cases h : x = root
  · rw [h,c.splitDualDepth_root]
    exact Nat.zero_le _
  · have hCut := (c.splitDualCut_root_marker p r m hN hV root hRoot x h hX).2
    unfold splitDualCut at hCut
    rw [c.splitFaceOwner_flip_descending] at hCut
    obtain ⟨k,hk,he⟩ := hCut
    have hDepth := hitDepth_iterate (Dual) root (ReachRoot) ((Dual) root) k hk.le
    rw [he] at hDepth
    exact Nat.le.intro hDepth

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
