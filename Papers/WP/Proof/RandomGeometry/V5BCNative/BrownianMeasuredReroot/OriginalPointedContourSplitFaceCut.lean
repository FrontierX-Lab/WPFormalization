import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualDescent

/-! Split each quadrangle at its two decreasing corners. A cut that
does not cross the inserted diagonal cannot leave just one crossing
original dart on that split boundary. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u v
variable {V : Type u} {A : Type v} {n : ℕ} (c : FiniteLabelledContour V n)
  (p : c.OppositeCornerPairing) (r : Option V)

local notation "D" => Dart n
local notation "DD" => RepointedDescendingDart c r
local notation "F" => c.facePermutation p
local notation "G" => c.contour.successorGraph
local notation "Down" => c.repointedDescends r

private theorem flip_flip (d : D) : dartFlip (dartFlip d) = d :=
  (dartFlip : Equiv.Perm D).left_inv d

private theorem face_four (a : D) : F (F (F (F a))) = a := by
  simpa only [Function.iterate_succ_apply',Function.iterate_zero_apply] using
    (c.facePermutation_exact_four p a).1

private theorem reverse_descends_of_ascends (a : D) (ha : ¬ Down a) : Down (dartFlip a) := by
  have h := c.repointed_distance_step r _ _ ((c.adjacent_iff_exists_dart _ _).mpr ⟨a,rfl,rfl⟩)
  unfold repointedDescends at ha ⊢
  rw [flip_flip]
  exact h.resolve_left ha

private theorem nextDescending_is_diagonal (d : DD) (k : ℕ) (hk₀ : 0 < k) (hk : k < 4)
    (hd : Down (((F : D → D)^[k]) d.val)) :
    c.repointedDiagonalFlip p r d = (⟨((F : D → D)^[k]) d.val,hd⟩ : DD) := by
  obtain ⟨z,_,hUnique⟩ := c.repointed_face_partner_unique p r d
  refine (hUnique _ (c.repointedDiagonalFlip_spec p r d)).trans (hUnique _ ⟨?_,?_⟩).symm
  · intro h
    exact (c.facePermutation_exact_four p d.val).2 k hk₀ hk (congrArg Subtype.val h)
  · apply (Quotient.sound ?_).symm
    exact ⟨(k : ℤ),by simp only [zpow_natCast,Equiv.Perm.coe_pow]⟩

private theorem dualNext_value (x : DD) : by
    classical
    exact (c.dualNext p r x).val =
      if Down (F (F (F (dartFlip x.val)))) then F (F (F (dartFlip x.val)))
      else F (F (dartFlip x.val)) := by
  classical
  rfl

private theorem dualNext_reverse_first (d : DD) (h : ¬ Down (F d.val)) :
    c.dualNext p r ⟨dartFlip (F d.val),reverse_descends_of_ascends c r _ h⟩ = d := by
  apply Subtype.ext
  rw [dualNext_value,flip_flip,face_four c p]
  exact ite_eq_left d.property

private theorem dualNext_reverse_second (d : DD) (h₁ : ¬ Down (F d.val))
    (h₂ : ¬ Down (F (F d.val))) :
    c.dualNext p r ⟨dartFlip (F (F d.val)),reverse_descends_of_ascends c r _ h₂⟩ = d := by
  apply Subtype.ext
  rw [dualNext_value,flip_flip,face_four c p,face_four c p]
  exact ite_eq_right h₁

/-- Any cut crossing the decreasing black dart of a split face, while
keeping its diagonal inside the cut pieces, crosses another black edge
whose decreasing dart has this face as its actual dual successor. -/
theorem dualNext_cut_incoming (colour : Option V → A) (d : DD)
    (hDiag : colour (c.dartVertex d.val) =
      colour (c.dartVertex (c.repointedDiagonalFlip p r d).val))
    (hOut : colour (c.dartVertex d.val) ≠ colour (c.dartVertex (dartFlip d.val))) :
    ∃ x : DD, c.dualNext p r x = d ∧
      colour (c.dartVertex x.val) ≠ colour (c.dartVertex (dartFlip x.val)) := by
  classical
  let colourDart (a : D) := colour (c.dartVertex a)
  have hs (a : D) : colourDart (dartFlip a) = colourDart (F a) := by
    exact congrArg colour (c.facePermutation_moves_to_endpoint p a).symm
  change colourDart d.val = colourDart (c.repointedDiagonalFlip p r d).val at hDiag
  have hFirst : colourDart d.val ≠ colourDart (F d.val) := fun h =>
    hOut (h.trans (hs d.val).symm)
  by_contra hNone
  have hAsc (a : D) (ha : ¬ Down a)
      (hNext : c.dualNext p r
          ⟨dartFlip a,reverse_descends_of_ascends c r a ha⟩ = d) :
      colourDart a = colourDart (F a) := by
    by_contra hNe
    apply hNone
    refine ⟨⟨dartFlip a,reverse_descends_of_ascends c r a ha⟩,hNext,?_⟩
    change colourDart (dartFlip a) ≠ colourDart (dartFlip (dartFlip a))
    rw [flip_flip,hs]
    exact fun h => hNe h.symm
  by_cases h₁ : Down (F d.val)
  · have hc := nextDescending_is_diagonal c p r d 1 (by decide) (by decide) h₁
    exact hFirst (hDiag.trans (congrArg (fun a : DD => colourDart a.val) hc))
  · have he := hAsc _ h₁ (dualNext_reverse_first c p r d h₁)
    by_cases h₂ : Down (F (F d.val))
    · have hc := nextDescending_is_diagonal c p r d 2 (by decide) (by decide) h₂
      exact hFirst ((hDiag.trans (congrArg (fun a : DD => colourDart a.val) hc)).trans he.symm)
    · have hef := hAsc _ h₂ (dualNext_reverse_second c p r d h₁ h₂)
      have h₃ : Down (F (F (F d.val))) := by
        have h := c.repointed_face_descent_count p r d.val
        change (if Down d.val then (1 : ℤ) else 0) + (if Down (F d.val) then 1 else 0) +
          (if Down (F (F d.val)) then 1 else 0) + (if Down (F (F (F d.val))) then 1 else 0) =
            2 at h
        rw [if_pos d.property,if_neg h₁,if_neg h₂] at h
        split at h <;> omega
      have hc := nextDescending_is_diagonal c p r d 3 (by decide) (by decide) h₃
      exact hFirst ((hDiag.trans (congrArg (fun a : DD => colourDart a.val) hc)).trans
        (he.trans hef).symm)

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
