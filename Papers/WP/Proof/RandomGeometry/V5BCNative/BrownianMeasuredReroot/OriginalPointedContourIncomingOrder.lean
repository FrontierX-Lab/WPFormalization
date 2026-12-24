import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDarts

/-! Local comparisons in the cyclic order of incoming darts at a
successor corner. Every position and comparison comes from the same
original finite contour and its exact successor targets. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u

variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

/-- The increasing rank in the cyclic contour starting at the target.
Incoming reverse darts with that target use the ranks of their sources. -/
def incomingRank (target source : Fin n) : ℤ :=
  ((source.val : ℤ) - (target.val : ℤ)) % (n : ℤ)

theorem incomingRank_wrap (i j : ℕ) :
    incomingRank (c.wrap j) (c.wrap i) = ((i : ℤ) - (j : ℤ)) % (n : ℤ) := by
  change (((i % n : ℕ) : ℤ) - ((j % n : ℕ) : ℤ)) % (n : ℤ) = _
  rw [Int.natCast_mod, Int.natCast_mod, Int.emod_sub_emod, Int.sub_emod_emod]

theorem incomingRank_of_source_before_target {i j : ℕ} (hij : i < j) (hturn : j < i + n) :
    incomingRank (c.wrap j) (c.wrap i) = (n : ℤ) + i - j := by
  rw [c.incomingRank_wrap]
  have hsub : (n : ℤ) + i - j - n = (i : ℤ) - j := by omega
  have hmod := Int.sub_emod_right ((n : ℤ) + i - j) n
  rw [hsub] at hmod
  rw [hmod]
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Every unrolled real successor is reached strictly inside the next
turn, wherever the source is represented on the unrolled contour. -/
theorem unrolled_corner_successor_in_next_turn {i j : ℕ} (hs : c.contour.IsSuccessorCorner i j) :
    i < j ∧ j < i + n := by
  let k := i / n
  let a := c.wrap i
  let p := c.targetRank a
  have hsplit : a.val + c.contour.size * k = i := Nat.mod_add_div i n
  have hp : c.contour.IsSuccessorTarget i (p.map (fun l => l + n * k)) := by
    rw [← hsplit]
    exact (c.contour.successorTarget_iff_period_shift a.val k p).mpr (c.targetRank_spec a)
  have hpos := c.contour.successorTarget_unique hp
    (show c.contour.IsSuccessorTarget i (some j) from hs)
  refine ⟨hs.1, ?_⟩
  cases ht : p with
  | none => simp [ht] at hpos
  | some l =>
      have hlt := (c.targetRank_in_next_turn a ht).2
      have hcast : l + n * k = j := by simpa only [ht, Option.map_some, Option.some.injEq] using hpos
      change a.val + n * k = i at hsplit
      omega

private theorem same_real_target_labels {i j q : Fin n}
    (hi : c.target i = some q) (hj : c.target j = some q) :
    c.label (c.vertex i) = c.label (c.vertex j) := by
  have h₁ := c.contour.down_pointedLabel (c.down_edgeTarget i)
  have h₂ := c.contour.down_pointedLabel (c.down_edgeTarget j)
  simp only [edgeTarget, hi, hj, Option.map_some, CyclicLabelledContour.pointedLabel,
    c.contour_label] at h₁ h₂
  omega

/-- A level side with a real target produces two reverse darts in the
same target fiber, at adjacent ranks in the increasing incoming order. -/
theorem level_side_real_target_consecutive {i j : ℕ}
    (hlevel : c.contour.label (c.contour.corner (i + 1)) = c.contour.label (c.contour.corner i))
    (hs : c.contour.IsSuccessorCorner i j) :
    c.target (c.wrap i) = some (c.wrap j) ∧
      c.target (c.wrap (i + 1)) = some (c.wrap j) ∧
      incomingRank (c.wrap j) (c.wrap (i + 1)) = incomingRank (c.wrap j) (c.wrap i) + 1 := by
  have hnext := (c.contour.successorTarget_iff_of_level_step i (some j) hlevel).mp hs
  have hs' : c.contour.IsSuccessorCorner (i + 1) j := hnext
  have h₁ := c.unrolled_corner_successor_in_next_turn hs
  have h₂ := c.unrolled_corner_successor_in_next_turn hs'
  refine ⟨c.target_eq_of_unrolled i (some j) hs,
    c.target_eq_of_unrolled (i + 1) (some j) hs', ?_⟩
  rw [c.incomingRank_of_source_before_target h₁.1 h₁.2,
    c.incomingRank_of_source_before_target h₂.1 h₂.2]
  omega

/-- At the added point the incoming order is the cyclic order of the
minimum-label corners. Consecutive level sides are successive in that
order, even if the second corner is the first corner of the next turn. -/
theorem level_side_distinguished_target_consecutive (i : ℕ) (hn : 1 < n)
    (hlevel : c.contour.label (c.contour.corner (i + 1)) = c.contour.label (c.contour.corner i))
    (hmin : c.contour.label (c.contour.corner i) = c.contour.minimum) :
    c.target (c.wrap i) = none ∧ c.target (c.wrap (i + 1)) = none ∧
      incomingRank (c.wrap i) (c.wrap (i + 1)) = 1 := by
  have hmin' : c.contour.IsSuccessorTarget (i + 1) none :=
    (c.contour.successorTarget_iff_of_level_step i none hlevel).mp hmin
  refine ⟨c.target_eq_of_unrolled i none hmin, c.target_eq_of_unrolled (i + 1) none hmin', ?_⟩
  rw [c.incomingRank_wrap, show ((i + 1 : ℕ) : ℤ) - (i : ℤ) = 1 by omega]
  exact Int.emod_eq_of_lt (by omega) (by omega)

private theorem rank_wrap_interpolation {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hturn : j < i + n) (s : Fin n)
    (h₁ : incomingRank (c.wrap j) (c.wrap i) < incomingRank (c.wrap j) s)
    (h₂ : incomingRank (c.wrap j) s < incomingRank (c.wrap j) (c.wrap k)) :
    ∃ l, i < l ∧ l < k ∧ c.wrap l = s := by
  rw [c.incomingRank_of_source_before_target (hik.trans hkj) hturn] at h₁
  rw [c.incomingRank_of_source_before_target hkj (by omega : j < k + n)] at h₂
  let r : ℤ := (j : ℤ) - n + incomingRank (c.wrap j) s
  have hri : (i : ℤ) < r := by dsimp [r]; omega
  have hrk : r < (k : ℤ) := by dsimp [r]; omega
  have hr : 0 ≤ r := by omega
  have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  refine ⟨r.toNat, by omega, by omega, ?_⟩
  apply Fin.ext
  change r.toNat % n = s.val
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod, hcast]
  have hrank : incomingRank (c.wrap j) s = ((s.val : ℤ) - j) % (n : ℤ) := by
    change ((s.val : ℤ) - ((j % n : ℕ) : ℤ)) % (n : ℤ) = _
    rw [Int.natCast_mod, Int.sub_emod_emod]
  change ((j : ℤ) - n + incomingRank (c.wrap j) s) % (n : ℤ) = (s.val : ℤ)
  rw [hrank, Int.add_emod_emod]
  have hsum : (j : ℤ) - n + ((s.val : ℤ) - j) = (s.val : ℤ) - n := by omega
  rw [hsum, Int.sub_emod_right]
  have hsn := s.isLt
  exact Int.emod_eq_of_lt (by omega) (by omega)

/-- On a rising side, the reverse dart at the original lower corner
and the reverse dart from the return corner belong to the same real
target fiber. Their increasing ranks have no intervening dart in that
fiber, even when the side traverses several contour corners. -/
theorem rise_side_real_target_consecutive {i k j : ℕ}
    (hrise : c.contour.label (c.contour.corner (i + 1)) =
      c.contour.label (c.contour.corner i) + 1)
    (hreturn : c.contour.IsSuccessorCorner (i + 1) k) (hs : c.contour.IsSuccessorCorner i j) :
    c.target (c.wrap i) = some (c.wrap j) ∧ c.target (c.wrap k) = some (c.wrap j) ∧
      incomingRank (c.wrap j) (c.wrap i) < incomingRank (c.wrap j) (c.wrap k) ∧
      ∀ s : Fin n, c.target s = some (c.wrap j) →
        ¬ (incomingRank (c.wrap j) (c.wrap i) < incomingRank (c.wrap j) s ∧
          incomingRank (c.wrap j) s < incomingRank (c.wrap j) (c.wrap k)) := by
  have hks : c.contour.IsSuccessorCorner k j :=
    (c.contour.successorTarget_iff_after_unit_rise hrise hreturn (some j)).mp hs
  have h₁ := c.unrolled_corner_successor_in_next_turn hs
  have h₂ := c.unrolled_corner_successor_in_next_turn hks
  have hik : i < k := by have h := hreturn.1; omega
  have hi := c.target_eq_of_unrolled i (some j) hs
  have hk := c.target_eq_of_unrolled k (some j) hks
  refine ⟨hi, hk, ?_, ?_⟩
  · rw [c.incomingRank_of_source_before_target h₁.1 h₁.2,
      c.incomingRank_of_source_before_target h₂.1 h₂.2]
    omega
  · intro s ht h
    obtain ⟨l, hil, hlk, hls⟩ := c.rank_wrap_interpolation hik h₂.1 h₁.2 s h.1 h.2
    have hsame : c.contour.label (c.contour.corner i) = c.contour.label (c.contour.corner l) := by
      simpa only [c.contour_label, c.contour_corner, hls] using c.same_real_target_labels hi ht
    rcases eq_or_lt_of_le (show i + 1 ≤ l by omega) with heq | hlt
    · rw [← heq] at hsame
      omega
    · have hlarge := hreturn.2.2 l hlt hlk
      omega

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
