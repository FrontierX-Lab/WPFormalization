import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalContourActiveEdges
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstVertexClock

/-! Active marks at physical times of the original unlabelled Dyck contour.
Their intersection has the exact height at any intervening minimum. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep FiniteLabelledContour

variable {m : ℕ} (hm : 0 < m) (q : PlaneShape m)

local notation "F" => DyckWord.toTree (Subtype.val q)
local notation "L" => planeContour (F)
local notation "Rank" => Fin (List.length (L))
local notation "opp" => planeContourOppositePerm (F)
local notation "Time" => Fin (2 * m + 1)

theorem planeShape_up_iff (i : Rank) :
    ((L).get i).step = U ↔ i < opp i := by
  have h (j : Rank) : (L).idxOf ((L).get j) = j.val :=
    (planeContour_nodup (F)).idxOf_getElem _ j.isLt
  rw [planeContour_step_up_iff_earlier _ _ (List.get_mem _ _),
    ← planeContourOppositePerm_get, h, h]
  rfl

private theorem planeShape_up_count (i : Rank) (hi : i < opp i) :
    (q.val.toList.take (i.val + 1)).count U = (q.val.toList.take i.val).count U + 1 := by
  have e : q.val.toList = (L).map PlaneContourVisit.step := by
    rw [planeContour_steps, DyckWord.ofTree_toTree]
  have h : i.val < ((L).map PlaneContourVisit.step).length := by
    rw [List.length_map]
    exact i.isLt
  rw [e, List.take_succ_eq_append_getElem h, List.count_append, List.getElem_map,
    show (L)[i.val].step = U from (planeShape_up_iff q i).mpr hi]
  simp

private theorem up_count_lt (i : Rank) (hi : i < opp i) :
    (q.val.toList.take i.val).count U < m := by
  have h := (List.take_sublist (i.val + 1) q.val.toList).count_le U
  rw [planeShape_up_count q i hi] at h
  exact h.trans q.property.le

/-- On every upward step this is the corresponding preorder mark.
Downward steps will never enter an active set. -/
def planeMarkIndex (i : Rank) : Fin m :=
  if h : i < opp i then ⟨_, up_count_lt q i h⟩ else ⟨0, hm⟩

theorem planeMarkIndex_val (i : Rank) (hi : i < opp i) :
    (planeMarkIndex hm q i).val = (q.val.toList.take i.val).count U := by
  rw [planeMarkIndex, dite_eq_left hi]

private theorem markIndex_mono (i j : Rank) (hi : i < opp i) (hj : j < opp j)
    (hij : i < j) : planeMarkIndex hm q i < planeMarkIndex hm q j := by
  have h : i.val + 1 ≤ j.val := hij
  have h' := (List.take_sublist_take_left (l := q.val.toList) h).count_le U
  rw [planeShape_up_count q i hi] at h'
  rw [Fin.lt_def, planeMarkIndex_val hm q i hi, planeMarkIndex_val hm q j hj]
  exact h'

theorem markIndex_injective (i j : Rank) (hi : i < opp i) (hj : j < opp j)
    (he : planeMarkIndex hm q i = planeMarkIndex hm q j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact ((markIndex_mono hm q i j hi hj h).ne he).elim
  · exact h
  · exact ((markIndex_mono hm q j i hj hi h).ne he.symm).elim

theorem active_up (k : ℕ) (i : Rank) (hi : i ∈ activeReturnEdges opp k) : i < opp i :=
  let h := (mem_activeReturnEdges _ _ _).mp hi
  h.1.trans_le h.2

def activeMarks (k : ℕ) : Finset (Fin m) :=
  (activeReturnEdges opp k).image (planeMarkIndex hm q)

theorem activeMarks_sum (k : ℕ) (f : Fin m → ℝ) :
    ∑ r ∈ activeMarks hm q k, f r = ∑ i ∈ activeReturnEdges opp k, f (planeMarkIndex hm q i) := by
  unfold activeMarks
  exact Finset.sum_image (fun i hi j hj => markIndex_injective hm q i j
    (active_up q k i hi) (active_up q k j hj))

theorem activeMarks_card (k : Time) :
    (activeMarks hm q k.val).card = planeDyckPrefixHeight q.val k.val := by
  unfold activeMarks
  rw [Finset.card_image_of_injOn (fun i hi j hj => markIndex_injective hm q i j
    (active_up q _ i hi) (active_up q _ j hj))]
  apply card_activeReturnEdges_eq_of_height_steps _ (planeContourOppositePerm_involutive (F))
    (planeContourOppositePerm_ne_self (F)) _ (by simp [planeDyckPrefixHeight])
  · intro i hi
    have he := planeContour_prefixHeight_step (F) i
    simp only [DyckWord.ofTree_toTree, planeShape_up_iff, ite_eq_left hi] at he
    exact he
  · intro i hi
    have he := planeContour_prefixHeight_step (F) i
    simp only [DyckWord.ofTree_toTree, planeShape_up_iff, ite_eq_right (not_lt.mpr hi.le)] at he
    exact he
  · rw [planeContour_dyck_duration, q.property]
    exact Nat.le_of_lt_succ k.isLt

theorem activeMarks_inter (i j l : Time) (hil : i ≤ l) (hlj : l ≤ j)
    (hmin : ∀ k : Time, i ≤ k → k ≤ j →
      planeDyckPrefixHeight q.val l.val ≤ planeDyckPrefixHeight q.val k.val) :
    activeMarks hm q i.val ∩ activeMarks hm q j.val = activeMarks hm q l.val := by
  have hUp (x : Rank)
      (hx : x ∈ (↑(activeReturnEdges opp i.val) ∪ ↑(activeReturnEdges opp j.val) : Set Rank)) :
      x < opp x := hx.elim (active_up q _ x) (active_up q _ x)
  unfold activeMarks
  rw [← Finset.image_inter_of_injOn _ _ (fun x hx y hy =>
    markIndex_injective hm q x y (hUp x hx) (hUp y hy))]
  congr 1
  apply activeReturnEdges_inter_of_min _ (planeDyckPrefixHeight q.val) _
    i.val l.val j.val hil hlj
  · intro k hik hkj
    exact hmin ⟨k, hkj.trans_lt j.isLt⟩ hik hkj
  · intro x hx
    have h := planeContour_opposite_first_height_return (F) x (opp x) hx
      (planeContourOppositePerm_get (F) x)
    rwa [DyckWord.ofTree_toTree] at h

/-- Indicator of the edges on the ancestral line, in the actual input order. -/
def coeffs (k : Time) (r : Fin m) : ℝ :=
  if h : 0 < m then if r ∈ activeMarks h q k.val then 1 else 0 else 0

theorem coeffs_le (k : Time) (r : Fin m) : |coeffs q k r| ≤ 1 := by
  unfold coeffs
  split_ifs <;> simp

include hm in
theorem coeffs_cov (i j l : Time) (hil : i ≤ l) (hlj : l ≤ j)
    (hmin : ∀ k : Time, i ≤ k → k ≤ j →
      planeDyckPrefixHeight q.val l.val ≤ planeDyckPrefixHeight q.val k.val) :
    ∑ r, coeffs q i r * coeffs q j r = (planeDyckPrefixHeight q.val l.val : ℝ) := by
  have h (r : Fin m) : coeffs q i r * coeffs q j r =
      if r ∈ activeMarks hm q i.val ∩ activeMarks hm q j.val then (1 : ℝ) else 0 := by
    simp only [coeffs, dite_eq_left hm, Finset.mem_inter]
    split_ifs <;> simp_all
  simp_rw [h, activeMarks_inter hm q i j l hil hlj hmin]
  simp [activeMarks_card]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
