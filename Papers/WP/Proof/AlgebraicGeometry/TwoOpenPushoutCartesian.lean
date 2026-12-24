import Mathlib.AlgebraicGeometry.Limits

/-! Identifying the actual chart restrictions of a morphism from a two-open scheme gluing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {I L R : Scheme} (left : I ⟶ L) (right : I ⟶ R)
    [IsOpenImmersion left] [IsOpenImmersion right]

private theorem pushout_mem_chart (z : (pushout left right : Scheme)) :
    z ∈ (pushout.inl left right).opensRange ∨ z ∈ (pushout.inr left right).opensRange := by
  let cover := Scheme.IsLocallyDirected.openCover (span left right)
  obtain ⟨j, x, hx⟩ := cover.exists_eq z
  change colimit.ι (span left right) j x = z at hx
  match j with
  | WalkingSpan.left => exact Or.inl ⟨x, hx⟩
  | WalkingSpan.right => exact Or.inr ⟨x, hx⟩
  | WalkingSpan.zero =>
    have h : left ≫ pushout.inl left right = colimit.ι (span left right) WalkingSpan.zero :=
      colimit.w (span left right) WalkingSpan.Hom.fst
    rw [← h, Scheme.Hom.comp_apply] at hx
    exact Or.inl ⟨left x, hx⟩

variable {P PL PR : Scheme} (f : pushout left right ⟶ P)
    (l : L ⟶ PL) (r : R ⟶ PR) (iL : PL ⟶ P) (iR : PR ⟶ P)
    [IsOpenImmersion iL] [IsOpenImmersion iR]

/-- If each opposite-chart preimage is the prescribed gluing open, the chart
maps of the glued morphism are its actual Cartesian restrictions. -/
theorem pushoutCharts_isPullback
    (hl : pushout.inl left right ≫ f = l ≫ iL)
    (hr : pushout.inr left right ≫ f = r ≫ iR)
    (hlOverlap : l ⁻¹ᵁ (iL ⁻¹ᵁ iR.opensRange) = left.opensRange)
    (hrOverlap : r ⁻¹ᵁ (iR ⁻¹ᵁ iL.opensRange) = right.opensRange) :
    IsPullback l (pushout.inl left right) iL f ∧
      IsPullback r (pushout.inr left right) iR f := by
  have : IsOpenImmersion (pushout.inl left right) := by
    change IsOpenImmersion (colimit.ι (span left right) WalkingSpan.left)
    infer_instance
  have : IsOpenImmersion (pushout.inr left right) := by
    change IsOpenImmersion (colimit.ι (span left right) WalkingSpan.right)
    infer_instance
  constructor
  · apply IsOpenImmersion.isPullback _ _ _ _ hl
    ext z
    constructor
    · intro hz
      rcases pushout_mem_chart left right z with hzL | ⟨zR, rfl⟩
      · exact hzL
      · change zR ∈ (pushout.inr left right ≫ f) ⁻¹ᵁ iL.opensRange at hz
        rw [hr, Scheme.Hom.comp_preimage, hrOverlap] at hz
        obtain ⟨t, rfl⟩ := hz
        exact ⟨left t, by
          rw [← Scheme.Hom.comp_apply, pushout.condition, Scheme.Hom.comp_apply]⟩
    · rintro ⟨zL, rfl⟩
      change zL ∈ (pushout.inl left right ≫ f) ⁻¹ᵁ iL.opensRange
      rw [hl, Scheme.Hom.comp_preimage]
      exact ⟨l zL, rfl⟩
  · apply IsOpenImmersion.isPullback _ _ _ _ hr
    ext z
    constructor
    · intro hz
      rcases pushout_mem_chart left right z with ⟨zL, rfl⟩ | hzR
      · change zL ∈ (pushout.inl left right ≫ f) ⁻¹ᵁ iR.opensRange at hz
        rw [hl, Scheme.Hom.comp_preimage, hlOverlap] at hz
        obtain ⟨t, rfl⟩ := hz
        exact ⟨right t, by
          rw [← Scheme.Hom.comp_apply, ← pushout.condition, Scheme.Hom.comp_apply]⟩
      · exact hzR
    · rintro ⟨zR, rfl⟩
      change zR ∈ (pushout.inr left right ≫ f) ⁻¹ᵁ iR.opensRange
      rw [hr, Scheme.Hom.comp_preimage]
      exact ⟨r zR, rfl⟩

end AlgebraicGeometry
