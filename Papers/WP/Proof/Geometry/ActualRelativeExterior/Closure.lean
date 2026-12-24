import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior

/-! OWN consequences of the EXACT adopted relative models. These proofs
identify the actual closure-minus-component with its whole attaching circle;
no incidence catalogue or filling field is introduced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.RelativeIncidence
open Set WP.V5.Stage1.SupportRelativeCandidate
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma closure_range (V : Set X) (e : Y ≃ₜ closure V) :
    range (fun y => (e y).val) = closure V := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (e y).property
  · intro hx
    exact ⟨e.symm ⟨x, hx⟩, by simp⟩

lemma closure_sdiff_image (V : Set X) (e : Y ≃ₜ closure V) (S : Set Y) :
    closure V \ (fun y => (e y).val) '' S = (fun y => (e y).val) '' Sᶜ := by
  calc
    closure V \ (fun y => (e y).val) '' S =
        range (fun y => (e y).val) \ (fun y => (e y).val) '' S :=
      congrArg (fun T : Set X => T \ (fun y => (e y).val) '' S) (closure_range V e).symm
    _ = _ := (image_compl_eq_range_sdiff_image (Subtype.val_injective.comp e.injective) S).symm

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma image_fiber_zero {T : Type} (t : T) (f : Y × T → X) :
    f '' {z | z.2 = t} = range (fun y => f (y, t)) := by
  ext x
  constructor
  · rintro ⟨⟨y, s⟩, hs, rfl⟩
    change s = t at hs
    subst s
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(y, t), rfl, rfl⟩

/-- The closed disk model's WHOLE actual attachment is exactly the
closure minus the actual complementary component. -/
theorem relativeDisk_attachment {V A : Set X} (h : RelativeDisk V A) :
    closure V \ V = A := by
  obtain ⟨e, hi, hb⟩ := h
  conv_lhs => arg 2; rw [← hi]
  rw [closure_sdiff_image]
  have hcomp : {z : ClosedDisk | dist z.val 0 < 1}ᶜ =
      {z : ClosedDisk | dist z.val 0 = 1} := by
    ext z
    change (¬dist z.val 0 < 1) ↔ dist z.val 0 = 1
    have hz : dist z.val 0 ≤ 1 := z.property
    constructor <;> intro h <;> linarith
  rwa [hcomp]

/-- A relative physical annulus includes its actual physical endpoint;
ONLY the zero attaching circle is removed from its closed component. -/
theorem relativeBoundaryAnnulus_attachment {V A B : Set X}
    (h : RelativeBoundaryAnnulus V A B) : closure V \ V = A := by
  obtain ⟨e, hi, hzero, _⟩ := h
  conv_lhs => arg 2; rw [← hi]
  rw [closure_sdiff_image]
  have hcomp : {z : LoopCircle × unitInterval | 0 < z.2.val}ᶜ =
      {z : LoopCircle × unitInterval | z.2 = 0} := by
    ext z
    change (¬0 < z.2.val) ↔ z.2 = 0
    constructor
    · intro hz
      apply Subtype.ext
      change z.2.val = 0
      linarith [z.2.property.1]
    · intro hz
      rw [hz]
      exact lt_irrefl (0 : ℝ)
  rw [hcomp, image_fiber_zero]
  exact hzero

/-- The proper relative cusp closure has exactly its whole zero attaching
circle as closure minus component. -/
theorem relativeCusp_attachment {V A : Set X} (h : RelativeCusp V A) :
    closure V \ V = A := by
  obtain ⟨e, hi, hzero⟩ := h
  conv_lhs => arg 2; rw [← hi]
  rw [closure_sdiff_image]
  have hcomp : {z : LoopCircle × Ici (0 : ℝ) | 0 < z.2.val}ᶜ =
      {z : LoopCircle × Ici (0 : ℝ) | z.2 = ⟨0, by simp⟩} := by
    ext z
    change (¬0 < z.2.val) ↔ z.2 = (⟨0, by simp⟩ : Ici (0 : ℝ))
    constructor
    · intro hz
      apply Subtype.ext
      change z.2.val = 0
      exact le_antisymm (le_of_not_gt hz) z.2.property
    · intro hz
      rw [hz]
      exact lt_irrefl (0 : ℝ)
  rw [hcomp, image_fiber_zero]
  exact hzero

/-- All three exact adopted cases have the same literal attachment law. -/
theorem relative_cases_attachment {V A : Set X} {b : ℕ} {B : Fin b → Set X}
    (h : RelativeDisk V A ∨ (∃ j, RelativeBoundaryAnnulus V A (B j)) ∨ RelativeCusp V A) :
    closure V \ V = A := by
  rcases h with hd | ⟨j, ha⟩ | hc
  · exact relativeDisk_attachment hd
  · exact relativeBoundaryAnnulus_attachment ha
  · exact relativeCusp_attachment hc

end WP.V5.Stage1.RelativeIncidence
