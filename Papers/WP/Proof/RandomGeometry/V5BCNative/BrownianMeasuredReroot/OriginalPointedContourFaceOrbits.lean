import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourRotationRules

/-! Each face orbit follows the two oriented sides of the corresponding
original tree edge. The constructed permutation performs one, two or
three steps along the first side according to its label difference. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u

variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n)

/-- The number of face-permutation steps along one original contour
side. The opposite side has the negative label increment. -/
noncomputable def contourSideStepCount (i : ℕ) : ℕ :=
  (2 + c.contour.label (c.contour.corner (i + 1)) - c.contour.label (c.contour.corner i)).toNat

private theorem oppositePairing_has_two_corners (pairing : c.OppositeCornerPairing) : 1 < n := by
  by_contra! hn
  let a : Fin n := ⟨0, c.size_pos⟩
  have hlt := (pairing.flip a).isLt
  have he : pairing.flip a = a := Fin.ext (show (pairing.flip a).val = 0 by omega)
  exact pairing.flip_ne_self a he

private theorem reverseLabels (pairing : c.OppositeCornerPairing) (i : ℕ) :
    c.contour.label (c.contour.corner (pairing.flip (c.wrap i)).val) =
      c.contour.label (c.contour.corner (i + 1)) ∧
    c.contour.label (c.contour.corner ((pairing.flip (c.wrap i)).val + 1)) =
      c.contour.label (c.contour.corner i) := by
  have hwrap : c.wrap ((c.wrap i).val + 1) = c.wrap (i + 1) := Fin.ext (Nat.mod_add_mod i n 1)
  constructor
  · simp only [c.contour_label, c.contour_corner_fin, c.contour_corner]
    rw [pairing.start_at_reverse, hwrap]
  · simp only [c.contour_label, c.contour_corner]
    rw [OppositeCornerPairing.end_at_reverse c pairing]

private theorem contourSide_bounds (pairing : c.OppositeCornerPairing) (i : ℕ) :
    c.contour.label (c.contour.corner i) ≤ c.contour.label (c.contour.corner (i + 1)) + 1 ∧
      c.contour.label (c.contour.corner (i + 1)) ≤ c.contour.label (c.contour.corner i) + 1 := by
  refine ⟨c.contour.label_step i, ?_⟩
  have h := c.contour.label_step (pairing.flip (c.wrap i)).val
  rwa [(c.reverseLabels pairing i).1, (c.reverseLabels pairing i).2] at h

/-- The first outgoing dart reached after the start of a side is the
outgoing dart of the reverse occurrence of the same original edge. -/
theorem facePermutation_along_side (pairing : c.OppositeCornerPairing) (i : ℕ) :
    ((c.facePermutation pairing : Dart n → Dart n)^[c.contourSideStepCount i]) (c.wrap i, false) =
      (pairing.flip (c.wrap i), false) ∧
    ∀ m, 0 < m → m < c.contourSideStepCount i →
      (((c.facePermutation pairing : Dart n → Dart n)^[m]) (c.wrap i, false)).2 = true := by
  let f : Dart n → Dart n := c.facePermutation pairing
  have ⟨hdown, hup⟩ := c.contourSide_bounds pairing i
  have hExit (h : c.contour.label (c.contour.corner i) ≤ c.contour.label (c.contour.corner (i + 1))) :
      f (c.wrap (i + 1), true) = (pairing.flip (c.wrap i), false) := by
    change c.vertexRotation pairing (c.wrap (i + 1), false) = _
    rw [c.vertexRotation_outgoing_of_empty pairing _ (c.nonfalling_side_end_incoming_empty i h),
      OppositeCornerPairing.cornerTurn_at_contour_end c pairing]
  rcases lt_trichotomy (c.contour.label (c.contour.corner (i + 1)))
      (c.contour.label (c.contour.corner i)) with h | h | h
  · have hlen : c.contourSideStepCount i = 1 := by unfold contourSideStepCount; omega
    have ⟨ht, _, hlast⟩ := c.falling_side_incoming_last i (by omega)
    rw [hlen]
    refine ⟨?_, fun m hm₀ hm₁ => by omega⟩
    change c.vertexRotation pairing (c.wrap i, true) = _
    rw [c.vertexRotation_incoming_last_exits pairing _ _ ht (fun s _ => hlast s),
      OppositeCornerPairing.cornerTurn_at_contour_end c pairing]
  · have hlen : c.contourSideStepCount i = 2 := by unfold contourSideStepCount; omega
    have h1 : f (c.wrap i, false) = (c.wrap (i + 1), true) := by
      change c.vertexRotation pairing (c.wrap i, true) = _
      obtain ⟨p, hp⟩ := c.contour.exists_successorTarget i
      cases p with
      | none =>
          have ⟨hi, hj, hr⟩ :=
            c.level_side_distinguished_target_consecutive i (c.oppositePairing_has_two_corners pairing) h hp
          have hne : c.wrap (i + 1) ≠ c.wrap i := by
            intro he
            rw [he, incomingRank, sub_self, Int.zero_emod] at hr
            omega
          apply c.vertexRotation_distinguished_to_next pairing _ _ hi hj
          intro s _
          rw [followingRank, ite_eq_right hne, hr]
          exact one_le_followingRank (c.wrap i) s
      | some j =>
          have ⟨hi, hj, hr⟩ := c.level_side_real_target_consecutive h hp
          apply c.vertexRotation_incoming_to_consecutive pairing _ _ _ hi hj (by omega)
          intro s _ hs
          omega
    have h2 := hExit h.ge
    rw [hlen]
    refine ⟨?_, ?_⟩
    · change f (f (c.wrap i, false)) = _
      rw [h1, h2]
    · intro m hm₀ hm₁
      have hm : m = 1 := by omega
      subst m
      change (f (c.wrap i, false)).2 = true
      rw [h1]
  · have hrise : c.contour.label (c.contour.corner (i + 1)) =
        c.contour.label (c.contour.corner i) + 1 := by omega
    have hlen : c.contourSideStepCount i = 3 := by unfold contourSideStepCount; omega
    have hmin := c.contour.minimum_le (c.contour.corner i)
    obtain ⟨k, hk⟩ := c.contour.exists_first_lower_corner (i + 1) (by omega)
    have h1 : f (c.wrap i, false) = (c.wrap k, true) := by
      change c.vertexRotation pairing (c.wrap i, true) = _
      obtain ⟨p, hp⟩ := c.contour.exists_successorTarget i
      cases p with
      | none =>
          have ⟨hi, hj, hnext⟩ := c.rising_side_distinguished_target_consecutive hrise hk hp
          exact c.vertexRotation_distinguished_to_next pairing _ _ hi hj hnext
      | some j =>
          have ⟨hi, hj, hlt, hbetween⟩ := c.rise_side_real_target_consecutive hrise hk hp
          exact c.vertexRotation_incoming_to_consecutive pairing _ _ _ hi hj hlt hbetween
    have h2 : f (c.wrap k, true) = (c.wrap (i + 1), true) := by
      change c.vertexRotation pairing (c.wrap k, false) = _
      obtain ⟨ht, hmin⟩ := c.rising_side_return_incoming_first hrise hk
      exact c.vertexRotation_outgoing_to_first pairing _ _ ht hmin
    have h3 := hExit h.le
    rw [hlen]
    refine ⟨?_, ?_⟩
    · change f (f (f (c.wrap i, false))) = _
      rw [h1, h2, h3]
    · intro m hm₀ hm₁
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · change (f (c.wrap i, false)).2 = true
        rw [h1]
      · change (f (f (c.wrap i, false))).2 = true
        rw [h1, h2]

private theorem wrap_fin_val (i : Fin n) : c.wrap i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- The two opposed sides of each tree edge use exactly four face
steps in total. -/
theorem contourSide_stepCount_add_reverse (pairing : c.OppositeCornerPairing) (i : ℕ) :
    c.contourSideStepCount i + c.contourSideStepCount (pairing.flip (c.wrap i)).val = 4 := by
  unfold contourSideStepCount
  rw [(c.reverseLabels pairing i).1, (c.reverseLabels pairing i).2]
  have ⟨hdown, hup⟩ := c.contourSide_bounds pairing i
  omega

/-- The face permutation returns to an outgoing dart after exactly
four steps. No smaller positive iterate returns to it. -/
theorem facePermutation_four_on_outgoing (pairing : c.OppositeCornerPairing) (a : Fin n) :
    ((c.facePermutation pairing : Dart n → Dart n)^[4]) (a, false) = (a, false) ∧
      ∀ m, 0 < m → m < 4 →
        ((c.facePermutation pairing : Dart n → Dart n)^[m]) (a, false) ≠ (a, false) := by
  let f : Dart n → Dart n := c.facePermutation pairing
  let i := a.val
  let b := pairing.flip a
  let j := b.val
  have hwrapi : c.wrap i = a := c.wrap_fin_val a
  have hwrapj : c.wrap j = b := c.wrap_fin_val b
  have hsum : c.contourSideStepCount i + c.contourSideStepCount j = 4 := by
    simpa only [hwrapi] using c.contourSide_stepCount_add_reverse pairing i
  have ⟨hi, hinside⟩ := c.facePermutation_along_side pairing i
  have ⟨hj, hinside'⟩ := c.facePermutation_along_side pairing j
  rw [hwrapi] at hi hinside
  rw [hwrapj] at hj hinside'
  have hback : pairing.flip b = a := pairing.involutive a
  rw [hback] at hj
  change (f^[c.contourSideStepCount i]) (a, false) = (b, false) at hi
  change (f^[c.contourSideStepCount j]) (b, false) = (a, false) at hj
  refine ⟨?_, ?_⟩
  · change (f^[4]) (a, false) = _
    rw [← hsum, Nat.add_comm, Function.iterate_add_apply, hi, hj]
  · intro m hm₀ hm₁ heq
    rcases lt_trichotomy m (c.contourSideStepCount i) with h | h | h
    · have hm := hinside m hm₀ h
      rw [heq] at hm
      contradiction
    · subst m
      rw [hi] at heq
      exact pairing.flip_ne_self a (congrArg Prod.fst heq)
    · have hrewrite : m = (m - c.contourSideStepCount i) + c.contourSideStepCount i := by omega
      have hm := hinside' (m - c.contourSideStepCount i) (by omega) (by omega)
      change (f^[m]) (a, false) = _ at heq
      rw [hrewrite, Function.iterate_add_apply, hi] at heq
      rw [heq] at hm
      contradiction

private theorem facePermutation_raises_label_on_reverse (pairing : c.OppositeCornerPairing)
    (d : Dart n) (hd : d.2 = true) :
    c.contour.pointedLabel (c.dartVertex (c.facePermutation pairing d)) =
      c.contour.pointedLabel (c.dartVertex d) + 1 := by
  rw [c.facePermutation_moves_to_endpoint]
  rcases d with ⟨i, b⟩
  change b = true at hd
  subst b
  exact (c.contour.down_pointedLabel (c.down_edgeTarget i)).symm

/-- Every face orbit meets an outgoing dart. If it consisted only of
reverse darts, the labels would increase at every step on a finite set. -/
theorem facePermutation_iterate_reaches_outgoing (pairing : c.OppositeCornerPairing) (d : Dart n) :
    ∃ m, (((c.facePermutation pairing : Dart n → Dart n)^[m]) d).2 = false := by
  classical
  let f : Dart n → Dart n := c.facePermutation pairing
  change ∃ m, ((f^[m]) d).2 = false
  by_contra! h
  have htrue (m : ℕ) : ((f^[m]) d).2 = true := by
    have hn := h m
    cases hb : ((f^[m]) d).2 <;> simp [hb] at hn ⊢
  let H (d : Dart n) := c.contour.pointedLabel (c.dartVertex d)
  let S := Finset.univ.image H
  have hmem (x : Dart n) : H x ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
  let M := S.max' ⟨H d, hmem d⟩
  have hBound (x : Dart n) : H x ≤ M := S.le_max' _ (hmem x)
  have hStep (m : ℕ) : H ((f^[m]) d) = H d + (m : ℤ) := by
    induction m with
    | zero => simp
    | succ m ih =>
        have hh := c.facePermutation_raises_label_on_reverse pairing ((f^[m]) d) (htrue m)
        change H (f ((f^[m]) d)) = H ((f^[m]) d) + 1 at hh
        rw [Function.iterate_succ_apply', hh, ih, Nat.cast_succ, add_assoc]
  let m := (M - H d).toNat + 1
  have hpos : 0 ≤ M - H d := sub_nonneg.mpr (hBound d)
  have hm : (m : ℤ) = M - H d + 1 := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hpos]
  have hs := hStep m
  have hb := hBound ((f^[m]) d)
  omega

/-- Every orbit of the constructed face permutation has exactly four
darts, assuming only the specified original opposite-corner pairing
and the native contour's bound on downward label steps. -/
theorem facePermutation_exact_four (pairing : c.OppositeCornerPairing) (d : Dart n) :
    ((c.facePermutation pairing : Dart n → Dart n)^[4]) d = d ∧
      ∀ k, 0 < k → k < 4 → ((c.facePermutation pairing : Dart n → Dart n)^[k]) d ≠ d := by
  let f : Dart n → Dart n := c.facePermutation pairing
  obtain ⟨m, hm⟩ := c.facePermutation_iterate_reaches_outgoing pairing d
  let e := (f^[m]) d
  have he : e = (e.1, false) := Prod.ext rfl hm
  obtain ⟨hfour, hshort⟩ := c.facePermutation_four_on_outgoing pairing e.1
  rw [← he] at hfour hshort
  have hcomm (k : ℕ) : (f^[m]) ((f^[k]) d) = (f^[k]) e := by
    rw [← Function.iterate_add_apply, Nat.add_comm m k, Function.iterate_add_apply]
  refine ⟨?_, ?_⟩
  · apply ((c.facePermutation pairing).injective.iterate m)
    exact (hcomm 4).trans hfour
  · intro k hpos hlt h
    apply hshort k hpos hlt
    rw [← hcomm k, h]

/-- The two outgoing darts in a face are precisely the paired contour
positions of its original tree edge. -/
theorem faceOutgoing_iff_paired (pairing : c.OppositeCornerPairing) (a b : Fin n) :
    (∃ m, m < 4 ∧ ((c.facePermutation pairing : Dart n → Dart n)^[m]) (a, false) = (b, false)) ↔
      b = a ∨ b = pairing.flip a := by
  let f : Dart n → Dart n := c.facePermutation pairing
  let i := a.val
  let j := (pairing.flip a).val
  have hwrapi : c.wrap i = a := c.wrap_fin_val a
  have hwrapj : c.wrap j = pairing.flip a := c.wrap_fin_val (pairing.flip a)
  have hsum : c.contourSideStepCount i + c.contourSideStepCount j = 4 := by
    simpa only [hwrapi] using c.contourSide_stepCount_add_reverse pairing i
  have ⟨hi, hinside⟩ := c.facePermutation_along_side pairing i
  have ⟨_, hinside'⟩ := c.facePermutation_along_side pairing j
  rw [hwrapi] at hi hinside
  rw [hwrapj] at hinside'
  change (f^[c.contourSideStepCount i]) (a, false) = (pairing.flip a, false) at hi
  constructor
  · rintro ⟨m, hm, he⟩
    by_cases hm₀ : m = 0
    · subst m
      exact Or.inl (congrArg Prod.fst he.symm)
    · rcases lt_trichotomy m (c.contourSideStepCount i) with h | h | h
      · have hpos := hinside m (Nat.pos_of_ne_zero hm₀) h
        rw [he] at hpos
        contradiction
      · rw [h, hi] at he
        exact Or.inr (congrArg Prod.fst he.symm)
      · have hrewrite : m = (m - c.contourSideStepCount i) + c.contourSideStepCount i := by omega
        have hpos := hinside' (m - c.contourSideStepCount i) (by omega) (by omega)
        change (f^[m]) (a, false) = (b, false) at he
        rw [hrewrite, Function.iterate_add_apply, hi] at he
        rw [he] at hpos
        contradiction
  · rintro (rfl | rfl)
    · exact ⟨0, by omega, rfl⟩
    · refine ⟨c.contourSideStepCount i, ?_, hi⟩
      have ⟨hl, hu⟩ := c.contourSide_bounds pairing j
      have hlen : 0 < c.contourSideStepCount j := by unfold contourSideStepCount; omega
      omega

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
