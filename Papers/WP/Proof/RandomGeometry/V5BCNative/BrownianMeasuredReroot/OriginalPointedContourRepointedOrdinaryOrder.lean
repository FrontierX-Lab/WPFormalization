import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourIncomingCutOrder
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRepointedIndex

/-! The recovered contour reads the actual rotational order inside every
ordinary block, beginning at the block's own descending corner. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

open Equiv.Perm

private theorem rotate_two_ranks {n d e : ℕ} (hd : 0 < d) (hdn : d < n)
    (hen : e < n) (hne : d ≠ e) :
    (e + n - d) % n < (0 + n - d) % n ↔ d < e := by
  rw [Nat.mod_eq_of_lt (show 0 + n - d < n by omega)]
  rcases lt_or_gt_of_ne hne with h | h
  · have he : e + n - d = e - d + n := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (show e - d < n by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (show e + n - d < n by omega)]
    omega

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)
  (m : ℕ) (hN : n = 2 * m) (hV : Nat.card V = m + 1)
  (root : RepointedDescendingDart c r) (hRoot : c.dartVertex (dartFlip root.val) = r)

local notation "DD" => RepointedDescendingDart c r
local notation "Red" => c.repointedContourCycle p r
local notation "Host" => c.incomingHostCorner p r m hN hV
local notation "Rank" => c.incomingHostRank p r m hN hV
local notation "Index" => c.repointedContourIndex p r m hN hV root hRoot
local notation "Cut" => c.splitDualCut p r m hN hV root hRoot

private theorem cut_before_own_host (d e : DD) (hd : c.dartVertex (dartFlip d.val) ≠ r)
    (hD : 0 < c.dualLow r d) (hne : d ≠ e) :
    let a := Host (dartFlip d.val) hd
    Cut d e.val ↔ (Index a).symm d < (Index a).symm e := by
  intro a
  obtain ⟨j, hj, hjn, hjd, hcut⟩ :=
    c.repointedContour_blackCut_interval p r m hN hV root hRoot d hD
  have hj' : ((Index d).symm a).val = j := by
    have hs : (Index d) ⟨j, hjn⟩ = a := by
      rw [c.repointedContourIndex_apply, Equiv.Perm.coe_pow]
      exact hjd
    exact congrArg Fin.val ((Index d).symm_apply_eq.mpr hs.symm)
  have he : ((Red : DD → DD)^[((Index d).symm e).val]) d = e := by
    simpa only [c.repointedContourIndex_apply, Equiv.Perm.coe_pow] using
      (Index d).apply_symm_apply e
  have h := hcut _ ((Index d).symm e).isLt
  rw [he, ← hj', c.repointedContourIndex_change_base p r m hN hV root hRoot a d e,
    c.repointedContourIndex_change_base p r m hN hV root hRoot a d a,
    c.repointedContourIndex_start] at h
  have hda : 0 < ((Index a).symm d).val := by
    by_contra! hzero
    have heq : d = a := by
      apply (Index a).symm.injective
      apply Fin.ext
      rw [c.repointedContourIndex_start]
      omega
    rw [← heq, c.repointedContourIndex_start] at hj'
    omega
  exact h.trans (rotate_two_ranks hda ((Index a).symm d).isLt ((Index a).symm e).isLt
    (fun heq => hne ((Index a).symm.injective (Fin.ext heq))))

/-- For two incoming incidences assigned to the same genuine corner,
the order in its block is precisely the order in the recovered contour
when traversed from that corner. -/
theorem repointedContour_hostRank_lt_iff (d e : DD) (hd : c.dartVertex (dartFlip d.val) ≠ r)
    (he : c.dartVertex (dartFlip e.val) ≠ r)
    (hHost : Host (dartFlip d.val) hd = Host (dartFlip e.val) he) :
    let a := Host (dartFlip d.val) hd
    Rank (dartFlip d.val) hd < Rank (dartFlip e.val) he ↔
      (Index a).symm d < (Index a).symm e := by
  intro a
  by_cases hde : d = e
  · subst e
    simp
  have hD : 0 < c.dualLow r d :=
    Nat.pos_of_ne_zero (fun h => hd (c.repointed_successorGraph_connected.dist_eq_zero_iff.mp h))
  exact (c.incoming_block_rank_lt_iff_cut p r m hN hV root hRoot d e hD hd he hHost).trans
    ((c.splitDualCut_flip_of_other_descending p r m hN hV root hRoot d e hD
      (Ne.symm hde)).symm.trans
      (cut_before_own_host c p r m hN hV root hRoot d e hd hD hde))

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
