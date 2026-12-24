import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedHostReadout
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedPointOrder

/-! Reconstructing the successor contour after changing the distinguished
vertex preserves the genuine rotation, also at the new distinguished point. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour.RecoveredReadout

open Equiv.Perm

universe u v
variable {V : Type u} {U : Type v} {n l : ℕ}
  {c : FiniteLabelledContour V n} {p : c.OppositeCornerPairing} {r : Option V}
  {m : ℕ} {hN : n = 2 * m} {hV : Nat.card V = m + 1}
  {root : RepointedDescendingDart c r} {hRoot : c.dartVertex (dartFlip root.val) = r}
  {C : FiniteLabelledContour U l} {P : C.OppositeCornerPairing}
  (Z : RecoveredReadout c p r m hN hV root hRoot C P)

local notation "DD" => RepointedDescendingDart c r
local notation "Red" => c.repointedContourCycle p r
local notation "R" => c.vertexRotation p
local notation "Host" => c.incomingHostCorner p r m hN hV
local notation "Rank" => c.incomingHostRank p r m hN hV
local notation "Index" => c.repointedContourIndex p r m hN hV root hRoot
local notation "AtPoint" => fun d : DD => c.dartVertex (dartFlip (Subtype.val d)) = r

/-- Read either orientation as a physical dart. -/
def readDart (x : Dart l) : Dart n :=
  if x.2 then dartFlip (Z.J x.1).val else (Z.J x.1).val

private theorem positive {i j : Fin l} (hj : C.target j = some i) :
    0 < Rank (dartFlip (Z.J j).val) (Z.away hj) := by
  apply c.incomingHostRank_pos_of_up p r m hN hV
  have h := (Z.J j).property
  unfold repointedDescends at h ⊢
  rw [show dartFlip (dartFlip (Z.J j).val) = (Z.J j).val from
    (dartFlip : Equiv.Perm (Dart n)).left_inv _]
  omega

set_option maxHeartbeats 800000 in
-- Transport of the dependent host and rank uses two subtype equalities.
private theorem next_ordinary {x : Dart n} {i : Fin l} (hx : c.dartVertex x ≠ r)
    (hHost : Host x hx = Z.J i) :
    (R x = (Z.J (P.cornerTurn C i)).val ∧
      ∀ j (hj : C.target j = some i),
        Rank (dartFlip (Z.J j).val) (Z.away hj) ≤ Rank x hx) ∨
    ∃ k, ∃ hk : C.target k = some i, R x = dartFlip (Z.J k).val ∧
      Rank (dartFlip (Z.J k).val) (Z.away hk) = Rank x hx + 1 := by
  by_cases hDown : c.repointedDescends r (R x)
  · obtain ⟨hD, hLast⟩ := c.incoming_block_final_rotation p r m hN hV x hx hDown
    rw [hHost, ← Z.turn] at hD
    exact Or.inl ⟨congrArg Subtype.val hD.symm, fun j hj =>
      hLast _ (Z.away hj) (((Z.host_iff i j _).mp hj).trans hHost.symm)⟩
  · have hx' : c.dartVertex (R x) ≠ r := by
      rw [c.vertexRotation_preserves_vertex]
      exact hx
    obtain ⟨hR, hH⟩ := c.incomingHost_rotation_up p r m hN hV x hx hx' hDown
    have hFlip : dartFlip (dartFlip (R x)) = R x :=
      (dartFlip : Equiv.Perm (Dart n)).left_inv _
    have hUp : c.repointedDescends r (dartFlip (R x)) := by
      have h := c.repointed_distance_step r _ _
        ((c.adjacent_iff_exists_dart _ _).mpr ⟨R x, rfl, rfl⟩)
      unfold repointedDescends at hDown ⊢
      rw [hFlip]
      exact h.resolve_left hDown
    obtain ⟨k, hk⟩ := Z.J.surjective ⟨dartFlip (R x), hUp⟩
    have hy : dartFlip (Z.J k).val = R x := by rw [hk]; exact hFlip
    have ha : c.dartVertex (dartFlip (Z.J k).val) ≠ r := hy.symm ▸ hx'
    have he : (⟨dartFlip (Z.J k).val, ha⟩ : {y : Dart n // c.dartVertex y ≠ r}) =
        ⟨R x, hx'⟩ := Subtype.ext hy
    have hHost' := congrArg
      (fun y : {y : Dart n // c.dartVertex y ≠ r} => Host y.val y.property) he
    have hRank' := congrArg
      (fun y : {y : Dart n // c.dartVertex y ≠ r} => Rank y.val y.property) he
    have ht := (Z.host_iff i k ha).mpr (hHost'.trans (hH.trans hHost))
    exact Or.inr ⟨k, ht, hy.symm, hRank'.trans hR⟩

/-- A descending incidence starts its own block of incoming darts.
The next dart is the first in that block, or the next descending one. -/
theorem rotate_down (i : Fin l) :
    Z.readDart (C.vertexRotation P (i, false)) = R (Z.J i).val := by
  have hx : c.dartVertex (Z.J i).val ≠ r := by
    intro h
    have hd := (Z.J i).property
    rw [repointedDescends, h, SimpleGraph.dist_self] at hd
    omega
  have hz := c.incomingHostRank_eq_zero_of_down p r m hN hV (Z.J i) hx
  rcases Z.next_ordinary hx (c.incomingHostCorner_eq_self_of_down p r m hN hV (Z.J i) hx)
    with ⟨h, hLast⟩ | ⟨k, hk, h, hRank⟩
  · have hEmpty : ∀ j, C.target j ≠ some i := by
      intro j hj
      exact (Z.positive hj).not_ge ((hLast j hj).trans hz.le)
    rw [C.vertexRotation_outgoing_of_empty P i hEmpty]
    exact h.symm
  · have hFirst : ∀ j, C.target j = some i → incomingRank i k ≤ incomingRank i j := by
      intro j hj
      apply le_of_not_gt
      intro hlt
      have hlt' := (Z.incoming_lt_iff hj hk).mp hlt
      have hp := Z.positive hj
      omega
    rw [C.vertexRotation_outgoing_to_first P i k hk hFirst]
    exact h.symm

/-- The next incidence from an ordinary incoming dart is either its
consecutive incoming dart or the exit from the block. -/
theorem rotate_incoming {i j : Fin l} (hj : C.target j = some i) :
    Z.readDart (C.vertexRotation P (j, true)) = R (dartFlip (Z.J j).val) := by
  rcases Z.next_ordinary (Z.away hj) ((Z.host_iff i j _).mp hj)
    with ⟨h, hLast⟩ | ⟨k, hk, h, hRank⟩
  · have hMax : ∀ s, C.target s = some i → incomingRank i s ≤ incomingRank i j := by
      intro s hs
      exact le_of_not_gt (fun hlt => (hLast s hs).not_gt ((Z.incoming_lt_iff hj hs).mp hlt))
    rw [C.vertexRotation_incoming_last_exits P i j hj hMax]
    exact h.symm
  · have hlt := (Z.incoming_lt_iff hj hk).mpr (by omega)
    have hNext : ∀ s, C.target s = some i →
        ¬ (incomingRank i j < incomingRank i s ∧ incomingRank i s < incomingRank i k) := by
      rintro s hs ⟨hl, hr⟩
      have hl' := (Z.incoming_lt_iff hj hs).mp hl
      have hr' := (Z.incoming_lt_iff hs hk).mp hr
      omega
    rw [C.vertexRotation_incoming_to_consecutive P i j k hj hk hlt hNext]
    exact h.symm

private theorem point_first_return {i j : Fin l} (hi : C.target i = none)
    (hj : C.target j = none)
    (hNext : ∀ s, C.target s = none → followingRank i j ≤ followingRank i s) :
    by
      classical
      exact firstReturnPerm (Red) (AtPoint) ⟨Z.J i, (Z.point i).mp hi⟩ =
        ⟨Z.J j, (Z.point j).mp hj⟩ := by
  classical
  let rank := fun d : DD => ((Index (Z.J i)).symm d).val
  let after := fun d : DD => if rank d = 0 then (l : ℤ) else (rank d : ℤ)
  have hStart : rank (Z.J i) = 0 := c.repointedContourIndex_start p r m hN hV root hRoot _
  have hAfter (s : Fin l) : followingRank i s = after (Z.J s) := by
    have he : rank (Z.J s) = 0 ↔ s = i := by
      refine ⟨fun h => Z.J.injective ((Index (Z.J i)).symm.injective
        (Fin.ext (h.trans hStart.symm))), ?_⟩
      rintro rfl
      exact hStart
    unfold followingRank after
    rw [Z.rank_index]
    simp only [he]
    rfl
  have hMin (x : Subtype (AtPoint)) : after (Z.J j) ≤ after x.val := by
    obtain ⟨s, hs⟩ := Z.J.surjective x.val
    have hS := (Z.point s).mpr (by rw [hs]; exact x.property)
    rw [← hs, ← hAfter, ← hAfter]
    exact hNext s hS
  apply firstReturn_of_ordered_successor (Red)
    (c.repointedContourCycle_orderOf p r m hN hV root hRoot (Z.J i))
    (c.repointedContourCycle_single_orbit p r m hN hV root hRoot) (AtPoint) (Z.J i)
  change (if rank (Z.J i) < rank (Z.J j) then
    ∀ x : Subtype (AtPoint), rank (Z.J i) < rank x.val → rank (Z.J j) ≤ rank x.val
    else ∀ x : Subtype (AtPoint), rank x.val ≤ rank (Z.J i) ∧ rank (Z.J j) ≤ rank x.val)
  rw [hStart]
  split
  · rename_i h
    intro x hx
    have hM := hMin x
    unfold after at hM
    rw [ite_eq_right h.ne', ite_eq_right hx.ne'] at hM
    omega
  · rename_i h
    intro x
    have hM := hMin x
    have hLen : rank x.val < l :=
      lt_of_lt_of_eq ((Index (Z.J i)).symm x.val).isLt Z.length.symm
    unfold after at hM
    rw [ite_eq_left (Nat.eq_zero_of_not_pos h)] at hM
    split at hM <;> omega

/-- The order at the new point is cyclic, including the singleton case. -/
theorem rotate_point {i : Fin l} (hi : C.target i = none) :
    Z.readDart (C.vertexRotation P (i, true)) = R (dartFlip (Z.J i).val) := by
  classical
  let B := Finset.univ.filter (fun s => C.target s = none)
  have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hMin⟩ := B.exists_min_image (followingRank i) hB
  have ht := (Finset.mem_filter.mp hj).2
  have hNext : ∀ s, C.target s = none → followingRank i j ≤ followingRank i s :=
    fun s hs => hMin s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
  rw [C.vertexRotation_distinguished_to_next P i j hi ht hNext]
  have h := c.repointedPointRotation_eq_contour_firstReturn p r m hN hV root hRoot
    ⟨Z.J i, (Z.point i).mp hi⟩
  rw [Z.point_first_return hi ht hNext] at h
  exact h.symm

/-- The reconstructed successor rotation intertwines with the original
physical rotation on every dart, in both orientations. -/
theorem semiconj_rotation :
    Function.Semiconj Z.readDart (C.vertexRotation P) (c.vertexRotation p) := by
  rintro ⟨i, b⟩
  cases b
  · exact Z.rotate_down i
  · cases ht : C.target i with
    | none => exact Z.rotate_point ht
    | some j => exact Z.rotate_incoming ht

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour.RecoveredReadout
