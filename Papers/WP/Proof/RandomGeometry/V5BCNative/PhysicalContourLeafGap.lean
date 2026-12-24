import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeOrder
import Mathlib.Data.List.TakeWhile

/-! A leaf-free interval of the original directed contour uses at most
two consecutive chains of extreme children. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- Number of branches on the extreme path that always chooses the
specified child. The two branches retain their actual Boolean labels. -/
def extremeBranchLength (right : Bool) : AngleTree → ℕ
  | .nil => 0
  | .node _ L R => if right then extremeBranchLength right R + 1 else extremeBranchLength right L + 1

/-- Maximum extreme branch length beginning at an actual vertex. -/
def maxExtremeBranchLength : AngleTree → ℕ
  | .nil => 0
  | .node ab L R => max (max (maxExtremeBranchLength L) (maxExtremeBranchLength R))
      (max (extremeBranchLength true (.node ab L R)) (extremeBranchLength false (.node ab L R)))

private theorem extremeBranchLength_le_max (b : Bool) (T : AngleTree) :
    extremeBranchLength b T ≤ maxExtremeBranchLength T := by
  cases T with
  | nil => rfl
  | node ab L R =>
    have h := le_max_right (max (maxExtremeBranchLength L) (maxExtremeBranchLength R))
      (max (extremeBranchLength true (.node ab L R)) (extremeBranchLength false (.node ab L R)))
    cases b
    · exact (le_max_right _ _).trans h
    · exact (le_max_left _ _).trans h

/-- A flag marks the end of the entering visit of each actual nonroot
leaf. The implicit root is treated at the two endpoints of the clock. -/
def contourVisitHitsLeaf (T : AngleTree) (q : List Bool × Bool) : Bool :=
  match treeAfter T q.1 with
  | some .nil => q.2
  | _ => false

private def oppositeLeafFlags : AngleTree → List Bool
  | .nil => [true,false]
  | .node _ L R => [false] ++ oppositeLeafFlags R ++ oppositeLeafFlags L ++ [false]

private theorem visitHitsLeaf_cons (b : Bool) (ab : ℝ × ℝ) (L R : AngleTree) (q : List Bool × Bool) :
    contourVisitHitsLeaf (.node ab L R) (b :: q.1,q.2) =
      contourVisitHitsLeaf (if b then R else L) q := by
  cases b <;> rfl

private theorem contourOppositeVisits_map_leaf_eq (T : AngleTree) :
    (contourOppositeVisits T).map (contourVisitHitsLeaf T) = oppositeLeafFlags T := by
  induction T with
  | nil => rfl
  | node ab L R ihL ihR =>
    simp only [contourOppositeVisits,oppositeLeafFlags,List.map_append,List.map_singleton,List.map_map,
      Function.comp_def,visitHitsLeaf_cons,ite_true,Bool.false_eq_true,ite_false,ihL,ihR]
    rfl

private theorem true_mem_oppositeLeafFlags (T : AngleTree) : true ∈ oppositeLeafFlags T := by
  induction T with
  | nil => simp [oppositeLeafFlags]
  | node ab L R ihL ihR =>
    exact List.mem_append_left [false] (List.mem_append_left (oppositeLeafFlags L)
      (List.mem_append_right [false] ihR))

private def zeroPrefix (l : List Bool) : ℕ := (l.takeWhile (fun b => !b)).length
private def zeroSuffix (l : List Bool) : ℕ := zeroPrefix l.reverse

private theorem zeroPrefix_append {l r : List Bool} (h : true ∈ l) :
    zeroPrefix (l++r) = zeroPrefix l := by
  have hn : (l.takeWhile (fun b => !b)).length ≠ l.length := by
    intro he
    have hEq : l.takeWhile (fun b => !b) = l := (List.takeWhile_prefix _).eq_of_length he
    have ht := (List.takeWhile_eq_self_iff.mp hEq) true h
    contradiction
  simp [zeroPrefix,List.takeWhile_append,hn]

private theorem zeroPrefix_false_cons (l : List Bool) : zeroPrefix (false::l) = zeroPrefix l+1 := by
  simp [zeroPrefix]

private theorem oppositeLeafFlags_prefix_suffix (T : AngleTree) :
    zeroPrefix (oppositeLeafFlags T) = extremeBranchLength true T ∧
    zeroSuffix (oppositeLeafFlags T) = extremeBranchLength false T + 1 := by
  induction T with
  | nil => exact ⟨rfl,rfl⟩
  | node ab L R ihL ihR =>
    constructor
    · change zeroPrefix (false :: (oppositeLeafFlags R ++ oppositeLeafFlags L ++ [false])) = _
      rw [zeroPrefix_false_cons, List.append_assoc,zeroPrefix_append (true_mem_oppositeLeafFlags R),ihR.1]
      rfl
    · change zeroPrefix (([false] ++ oppositeLeafFlags R ++ oppositeLeafFlags L ++ [false]).reverse) = _
      simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
      rw [zeroPrefix_false_cons,zeroPrefix_append (List.mem_reverse.mpr (true_mem_oppositeLeafFlags L))]
      exact congrArg (·+1) ihL.2

private theorem falsePrefix_length {w l : List Bool} (h : w <+: l) (hFree : true ∉ w) :
    w.length ≤ zeroPrefix l := by
  obtain ⟨r,rfl⟩ := List.prefix_iff_exists_eq_append.mp h
  have hFalse (b : Bool) (hb : b ∈ w) : (!b) = true := by cases b <;> simp_all
  simp [zeroPrefix,List.takeWhile_append_of_pos hFalse]

private theorem falseSuffix_length {w l : List Bool} (h : w <:+ l) (hFree : true ∉ w) :
    w.length ≤ zeroSuffix l := by
  have hLen := falsePrefix_length (List.reverse_prefix.mpr h)
    (fun ht => hFree (List.mem_reverse.mp ht))
  simpa only [List.length_reverse,zeroSuffix] using hLen

private def FalseGapsBounded (l : List Bool) (d : ℕ) : Prop :=
  ∀ w, w <:+: l → true ∉ w → w.length ≤ d

private theorem falseGapsBounded_append (l r : List Bool) (d : ℕ)
    (hL : FalseGapsBounded l d) (hR : FalseGapsBounded r d)
    (hCross : zeroSuffix l + zeroPrefix r ≤ d) : FalseGapsBounded (l++r) d := by
  intro w hW hFree
  rcases List.infix_append_iff.mp hW with h | h | ⟨a,b,rfl,ha,hb⟩
  · exact hL w h hFree
  · exact hR w h hFree
  · have h1 := falseSuffix_length ha (fun h => hFree (List.mem_append_left b h))
    have h2 := falsePrefix_length hb (fun h => hFree (List.mem_append_right a h))
    simpa using (Nat.add_le_add h1 h2).trans hCross

private theorem singleton_false_gaps (d : ℕ) (hd : 1 ≤ d) : FalseGapsBounded [false] d := by
  intro w hw _
  exact hw.length_le.trans hd

private theorem oppositeLeafFlags_false_gaps (T : AngleTree) :
    FalseGapsBounded (oppositeLeafFlags T) (2*maxExtremeBranchLength T+1) := by
  induction T with
  | nil =>
    change FalseGapsBounded ([true] ++ [false]) 1
    apply falseGapsBounded_append _ _ 1 ?_ (singleton_false_gaps 1 le_rfl) (by decide)
    intro w hw hFree
    exact hw.length_le
  | node ab L R ihL ihR =>
    let H := maxExtremeBranchLength (.node ab L R)
    have hL : maxExtremeBranchLength L ≤ H := (le_max_left _ _).trans (le_max_left _ _)
    have hR : maxExtremeBranchLength R ≤ H := (le_max_right _ _).trans (le_max_left _ _)
    have hLH (w) (hw : w <:+: oppositeLeafFlags L) (hFree : true ∉ w) : w.length ≤ 2*H+1 :=
      (ihL w hw hFree).trans (by omega)
    have hRH (w) (hw : w <:+: oppositeLeafFlags R) (hFree : true ∉ w) : w.length ≤ 2*H+1 :=
      (ihR w hw hFree).trans (by omega)
    have hA : FalseGapsBounded ([false]++oppositeLeafFlags R) (2*H+1) := by
      apply falseGapsBounded_append _ _ _ (singleton_false_gaps _ (by omega)) hRH
      rw [(oppositeLeafFlags_prefix_suffix R).1]
      have ht := (extremeBranchLength_le_max true R).trans hR
      have hz : zeroSuffix [false] = 1 := rfl
      omega
    have hB : FalseGapsBounded (oppositeLeafFlags L++[false]) (2*H+1) := by
      apply falseGapsBounded_append _ _ _ hLH (singleton_false_gaps _ (by omega))
      rw [(oppositeLeafFlags_prefix_suffix L).2]
      have ht : extremeBranchLength false L+1 ≤ H := extremeBranchLength_le_max false (.node ab L R)
      have hz : zeroPrefix [false] = 1 := rfl
      omega
    rw [oppositeLeafFlags,List.append_assoc ([false]++oppositeLeafFlags R)]
    apply falseGapsBounded_append _ _ _ hA hB
    have ha : zeroSuffix ([false]++oppositeLeafFlags R) = zeroSuffix (oppositeLeafFlags R) := by
      unfold zeroSuffix
      rw [List.reverse_append,zeroPrefix_append (List.mem_reverse.mpr (true_mem_oppositeLeafFlags R))]
    rw [ha,zeroPrefix_append (true_mem_oppositeLeafFlags L),
      (oppositeLeafFlags_prefix_suffix R).2,(oppositeLeafFlags_prefix_suffix L).1]
    have hr := (extremeBranchLength_le_max false R).trans hR
    have hl := (extremeBranchLength_le_max true L).trans hL
    omega

/-- A contiguous block of the exactly labelled physical opposite contour
that misses all actual leaf turns has at most twice the longest one-sided
branch length, plus its possible endpoint step. -/
theorem contourOppositeVisits_leaf_free_gap_le (T : AngleTree)
    (W : List (List Bool × Bool)) (hW : W <:+: contourOppositeVisits T)
    (hFree : ∀ q ∈ W, contourVisitHitsLeaf T q = false) :
    W.length ≤ 2*maxExtremeBranchLength T+1 := by
  have hMap := hW.map (contourVisitHitsLeaf T)
  rw [contourOppositeVisits_map_leaf_eq] at hMap
  have hNo : true ∉ W.map (contourVisitHitsLeaf T) := by
    intro h
    obtain ⟨q,hq,hEq⟩ := List.mem_map.mp h
    simp [hFree q hq] at hEq
  simpa only [List.length_map] using
    oppositeLeafFlags_false_gaps T _ hMap hNo

end WP.V5.Brownian.BC
