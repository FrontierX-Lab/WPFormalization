import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourIncomingOrder

/-! Extreme incoming ranks and empty corner blocks for the canonical
successor darts. These are the local entrance and exit rules needed to
connect the two sides of a tree edge in the face permutation. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u

variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

private theorem wrap_add_turn (i : ℕ) : c.wrap (i + n) = c.wrap i :=
  Fin.ext (Nat.add_mod_right i n)

/-- Within a single turn, the canonical modular target identifies the
actual unrolled successor corner, with no ambiguity about its rank. -/
theorem target_wrap_eq_iff_corner_successor {i j : ℕ} (hij : i < j) (hturn : j < i + n) :
    c.target (c.wrap i) = some (c.wrap j) ↔ c.contour.IsSuccessorCorner i j := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := c.contour.exists_successorTarget i
    have ht := c.target_eq_of_unrolled i p hp
    cases p with
    | none => rw [h] at ht; contradiction
    | some k =>
        have hs : c.contour.IsSuccessorCorner i k := hp
        have hk := c.unrolled_corner_successor_in_next_turn hs
        have he : c.wrap j = c.wrap k := by
          rw [h, Option.map_some] at ht
          exact Option.some.inj ht
        have hjrank := c.incomingRank_of_source_before_target hij hturn
        have hkrank := c.incomingRank_of_source_before_target hk.1 hk.2
        rw [he, hkrank] at hjrank
        have hik : k = j := by omega
        rwa [hik] at hs
  · intro h
    exact c.target_eq_of_unrolled i (some j) h

private theorem incomingRank_nonneg (target source : Fin n) : 0 ≤ incomingRank target source := by
  have hn := target.isLt
  exact Int.emod_nonneg _ (by omega)

private theorem incomingRank_lt_size (target source : Fin n) :
    incomingRank target source < (n : ℤ) := by
  have hn := target.isLt
  exact Int.emod_lt_of_pos _ (by omega)

private theorem exists_rank_source_before (j : ℕ) (hj : n ≤ j) (s : Fin n) :
    ∃ l, l < j ∧ j ≤ l + n ∧ c.wrap l = s ∧ incomingRank (c.wrap j) s = (n : ℤ) + l - j := by
  let r : ℤ := (j : ℤ) - n + incomingRank (c.wrap j) s
  have hlo := incomingRank_nonneg (c.wrap j) s
  have hhi := incomingRank_lt_size (c.wrap j) s
  have hr : 0 ≤ r := by dsimp [r]; omega
  have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  refine ⟨r.toNat, by dsimp [r] at hcast; omega, by dsimp [r] at hcast; omega, ?_,
    by dsimp [r] at hcast; omega⟩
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

/-- A dart in a real target fiber lifts to the preceding turn
with the given unrolled target and the same incoming rank. -/
theorem exists_unrolled_incoming_source (j : ℕ) (hj : n ≤ j) (s : Fin n)
    (ht : c.target s = some (c.wrap j)) :
    ∃ l, c.contour.IsSuccessorCorner l j ∧ c.wrap l = s ∧
      incomingRank (c.wrap j) s = (n : ℤ) + l - j := by
  obtain ⟨l, hlj, hjn, hwrap, hrank⟩ := c.exists_rank_source_before j hj s
  have hlt : j < l + n := by
    by_contra! hle
    have he : j = l + n := le_antisymm hjn hle
    have hsame : c.wrap j = s := by rw [he, c.wrap_add_turn, hwrap]
    have ha := c.contour.down_pointedLabel (c.down_edgeTarget s)
    simp only [edgeTarget, ht, hsame, Option.map_some, CyclicLabelledContour.pointedLabel] at ha
    omega
  have hsuccess := (c.target_wrap_eq_iff_corner_successor hlj hlt).mp (by rwa [hwrap])
  exact ⟨l, hsuccess, hwrap, hrank⟩

/-- Along a falling side the immediate predecessor is the last
incoming dart of the target corner in increasing cyclic order. -/
theorem falling_side_incoming_last (i : ℕ)
    (hfall : c.contour.label (c.contour.corner (i + 1)) + 1 = c.contour.label (c.contour.corner i)) :
    c.target (c.wrap i) = some (c.wrap (i + 1)) ∧
      incomingRank (c.wrap (i + 1)) (c.wrap i) = (n : ℤ) - 1 ∧
      ∀ s : Fin n, incomingRank (c.wrap (i + 1)) s ≤ incomingRank (c.wrap (i + 1)) (c.wrap i) := by
  have hs := c.contour.successorCorner_of_unit_fall i hfall
  have hi := c.unrolled_corner_successor_in_next_turn hs
  have hr : incomingRank (c.wrap (i + 1)) (c.wrap i) = (n : ℤ) - 1 := by
    rw [c.incomingRank_of_source_before_target hi.1 hi.2]
    omega
  refine ⟨c.target_eq_of_unrolled i (some (i + 1)) hs, hr, ?_⟩
  intro s
  rw [hr]
  have h := incomingRank_lt_size (c.wrap (i + 1)) s
  omega

/-- After a level or rising side the ending corner has no incoming
successor dart. Such a dart would already hit a lower level at the
preceding corner, or start there at an insufficient label. -/
theorem nonfalling_side_end_incoming_empty (i : ℕ)
    (hside : c.contour.label (c.contour.corner i) ≤ c.contour.label (c.contour.corner (i + 1))) :
    ∀ s : Fin n, c.target s ≠ some (c.wrap (i + 1)) := by
  intro s ht
  let j := (i + 1) + n
  have hanchor : n ≤ j := by dsimp [j]; omega
  have ht' : c.target s = some (c.wrap j) := by
    simpa only [j, c.wrap_add_turn] using ht
  obtain ⟨l, hs, _, _⟩ := c.exists_unrolled_incoming_source j hanchor s ht'
  obtain ⟨hlj, hl, hfirst⟩ := hs
  have hlabel : c.contour.label (c.contour.corner j) + 1 = c.contour.label (c.contour.corner l) := hl
  have hside' : c.contour.label (c.contour.corner (i + n)) ≤ c.contour.label (c.contour.corner j) := by
    have ha : c.contour.corner (i + n) = c.contour.corner i := c.contour.periodic i
    have hb : c.contour.corner j = c.contour.corner (i + 1) := c.contour.periodic (i + 1)
    simpa only [ha, hb] using hside
  have hlpre : l ≤ i + n := by dsimp [j] at hlj; omega
  rcases eq_or_lt_of_le hlpre with heq | hlt
  · rw [heq] at hlabel
    omega
  · have hu := hfirst (i + n) hlt (by dsimp [j]; omega)
    omega

/-- At the return to the former lower level of a rising side, the
first incoming dart in that corner's increasing order is the reverse
dart from the side's immediate higher corner. -/
theorem rising_side_return_incoming_first {i k : ℕ}
    (hrise : c.contour.label (c.contour.corner (i + 1)) =
      c.contour.label (c.contour.corner i) + 1)
    (hreturn : c.contour.IsSuccessorCorner (i + 1) k) :
    c.target (c.wrap (i + 1)) = some (c.wrap k) ∧
      ∀ s : Fin n, c.target s = some (c.wrap k) →
        incomingRank (c.wrap k) (c.wrap (i + 1)) ≤ incomingRank (c.wrap k) s := by
  refine ⟨c.target_eq_of_unrolled (i + 1) (some k) hreturn, ?_⟩
  intro s hs
  let j := k + n
  have hj : n ≤ j := by dsimp [j]; omega
  have hs' : c.target s = some (c.wrap j) := by simpa only [j, c.wrap_add_turn] using hs
  obtain ⟨l, hls, _, hrank⟩ := c.exists_unrolled_incoming_source j hj s hs'
  have hreturnRank := c.unrolled_corner_successor_in_next_turn hreturn
  have hr := c.incomingRank_of_source_before_target hreturnRank.1 hreturnRank.2
  have hwrapj : c.wrap j = c.wrap k := c.wrap_add_turn k
  rw [hwrapj] at hrank
  by_contra! hsmall
  have hle : l ≤ i + n := by dsimp [j] at hrank; omega
  have hlabel := hls.2.1
  have hbefore := hreturn.2.1
  have hk : c.contour.corner j = c.contour.corner k := c.contour.periodic k
  have hi : c.contour.corner (i + n) = c.contour.corner i := c.contour.periodic i
  rw [hk] at hlabel
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq, hi] at hlabel
    omega
  · have hwithin : i + n < j := by
      have h := hreturn.1
      dsimp [j]
      omega
    have hu := hls.2.2 (i + n) hlt hwithin
    rw [hi] at hu
    omega

/-- In a cyclic list, the successor can return to its starting point
when it is the only list element. Rank that return at the end of a turn. -/
def followingRank (anchor source : Fin n) : ℤ :=
  if source = anchor then (n : ℤ) else incomingRank anchor source

theorem followingRank_wrap {i k : ℕ} (hik : i < k) (hturn : k ≤ i + n) :
    followingRank (c.wrap i) (c.wrap k) = (k : ℤ) - i := by
  rcases eq_or_lt_of_le hturn with heq | hlt
  · rw [heq, c.wrap_add_turn, followingRank, if_pos rfl]
    omega
  · have hr : incomingRank (c.wrap i) (c.wrap k) = (k : ℤ) - i := by
      rw [c.incomingRank_wrap]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have hne : c.wrap k ≠ c.wrap i := by
      intro h
      rw [h, incomingRank, sub_self, Int.zero_emod] at hr
      omega
    rw [followingRank, if_neg hne, hr]

/-- For a rising side out of a minimum corner, the return is precisely
the next minimum corner in the added vertex's increasing cyclic order.
If there is just one minimum corner, this next dart is the same dart. -/
theorem rising_side_distinguished_target_consecutive {i k : ℕ}
    (hrise : c.contour.label (c.contour.corner (i + 1)) =
      c.contour.label (c.contour.corner i) + 1)
    (hreturn : c.contour.IsSuccessorCorner (i + 1) k)
    (hmin : c.contour.label (c.contour.corner i) = c.contour.minimum) :
    c.target (c.wrap i) = none ∧ c.target (c.wrap k) = none ∧
      ∀ s : Fin n, c.target s = none →
        followingRank (c.wrap i) (c.wrap k) ≤ followingRank (c.wrap i) s := by
  have hkmin : c.contour.IsSuccessorTarget k none :=
    (c.contour.successorTarget_iff_after_unit_rise hrise hreturn none).mp hmin
  refine ⟨c.target_eq_of_unrolled i none hmin, c.target_eq_of_unrolled k none hkmin, ?_⟩
  have hik : i < k := by have h := hreturn.1; omega
  have hn : 1 < n := by have h := c.unrolled_corner_successor_in_next_turn hreturn; omega
  have hperiod : c.contour.corner (i + n) = c.contour.corner i := c.contour.periodic i
  have hk_turn : k ≤ i + n := by
    by_contra! h
    have hc := hreturn.2.2 (i + n) (by omega) h
    rw [hperiod] at hc
    omega
  intro s hs
  rw [c.followingRank_wrap hik hk_turn]
  by_cases he : s = c.wrap i
  · rw [he, followingRank, if_pos rfl]
    omega
  · rw [followingRank, if_neg he]
    by_contra! hlt
    obtain ⟨l, _, hle, hwrap, hrank⟩ :=
      c.exists_rank_source_before (i + n) (by omega) s
    rw [c.wrap_add_turn i] at hrank
    have hil : i < l := by
      have hi : i ≤ l := by omega
      refine lt_of_le_of_ne hi ?_
      intro h
      rw [← h] at hwrap
      exact he hwrap.symm
    have hlk : l < k := by omega
    have hlmin : c.contour.label (c.contour.corner l) = c.contour.minimum := by
      rw [c.contour_corner, c.contour_label, hwrap]
      exact (c.target_eq_none_iff s).mp hs
    rcases eq_or_lt_of_le (show i + 1 ≤ l by omega) with heq | hlt'
    · rw [← heq] at hlmin
      omega
    · have h := hreturn.2.2 l hlt' hlk
      omega

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
