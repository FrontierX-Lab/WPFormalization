import Mathlib.AlgebraicGeometry.Limits

/-! The intersection of the two charts in the pushout of open immersions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {I L R : Scheme} (l : I ⟶ L) (r : I ⟶ R)
    [IsOpenImmersion l] [IsOpenImmersion r]

/-- Points of the two genuine pushout charts agree exactly on the given overlap. -/
theorem pushoutCharts_eq_iff {x : L} {y : R} :
    pushout.inl l r x = pushout.inr l r y ↔ ∃ z : I, l z = x ∧ r z = y := by
  constructor
  · intro h
    let F := span l r
    change colimit.ι F WalkingSpan.left x = colimit.ι F WalkingSpan.right y at h
    obtain ⟨j, a, b, z, hx, hy⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff F).mp h
    cases j <;> cases a <;> cases b
    exact ⟨z, hx, hy⟩
  · rintro ⟨z, rfl, rfl⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

/-- The other chart cuts out precisely the original gluing open on the left. -/
theorem pushoutLeft_preimage_right :
    pushout.inl l r ⁻¹ᵁ (pushout.inr l r).opensRange = l.opensRange := by
  ext x
  change (∃ y : R, pushout.inr l r y = pushout.inl l r x) ↔ ∃ z : I, l z = x
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨z, hz, _⟩ := (pushoutCharts_eq_iff l r).mp h.symm
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨r z, ((pushoutCharts_eq_iff l r).mpr ⟨z, rfl, rfl⟩).symm⟩

/-- The other chart cuts out precisely the original gluing open on the right. -/
theorem pushoutRight_preimage_left :
    pushout.inr l r ⁻¹ᵁ (pushout.inl l r).opensRange = r.opensRange := by
  ext y
  change (∃ x : L, pushout.inl l r x = pushout.inr l r y) ↔ ∃ z : I, r z = y
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨z, _, hz⟩ := (pushoutCharts_eq_iff l r).mp h
    exact ⟨z, hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨l z, (pushoutCharts_eq_iff l r).mpr ⟨z, rfl, rfl⟩⟩

/-- The two given charts cover the pushout of their open overlap. -/
def pushoutTwoChartCover : (pushout l r : Scheme).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => if b then R else L)
    (fun b => match b with | false => pushout.inl l r | true => pushout.inr l r) (by
      intro z
      let 𝒰 := Scheme.IsLocallyDirected.openCover (span l r)
      obtain ⟨j, x, hx⟩ := 𝒰.exists_eq z
      change colimit.ι (span l r) j x = z at hx
      match j with
      | WalkingSpan.left => exact ⟨false, x, hx⟩
      | WalkingSpan.right => exact ⟨true, x, hx⟩
      | WalkingSpan.zero =>
        have h := colimit.w (span l r) WalkingSpan.Hom.fst
        change l ≫ pushout.inl l r = _ at h
        rw [← h, Scheme.Hom.comp_apply] at hx
        exact ⟨false, l x, hx⟩) (by
      intro b
      cases b
      · change IsOpenImmersion (colimit.ι (span l r) WalkingSpan.left)
        infer_instance
      · change IsOpenImmersion (colimit.ι (span l r) WalkingSpan.right)
        infer_instance)

end AlgebraicGeometry
