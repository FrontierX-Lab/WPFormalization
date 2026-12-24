import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.TotalMarkedFrickePairNormalization
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualMarkedFrickeCompactLifts
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeLengthWindow

/-! Local sections of the actual total marked Fricke quotient give
compact sets of original holonomy representatives across a length face. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.BasedCarrier WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap

variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (Z : Set (Fin n))

private theorem total_axial_word_iff_of_marked_eq (b : Deck R.val) (ρ σ : TotalRepresentation P Z)
    (h : totalMarkedProjection P Z ρ = totalMarkedProjection P Z σ) :
    IsAxial (ρ.val.2.hom b) ↔ IsAxial (σ.val.2.hom b) := by
  obtain ⟨_, c, hc⟩ := (totalMarkedClass_rep_eq_iff P Z ρ σ).mp h
  have he : σ.val.2.hom b = c⁻¹ * ρ.val.2.hom b * (c⁻¹)⁻¹ := by
    simpa only [inv_inv] using hc b
  rw [he, SupportConjugation.isAxial_conjugate_iff]

private theorem isOpen_total_actual_axial_word (b : Deck R.val) :
    IsOpen {ρ : TotalRepresentation P Z | IsAxial (ρ.val.2.hom b)} := by
  have h : IsOpen {a : PSL2 | IsAxial a} := by
    simpa only [mem_univ, and_true] using isOpen_axial_waist_length_window univ isOpen_univ
  exact h.preimage ((continuous_representation_evaluation R b).comp
    (continuous_snd.comp continuous_subtype_val))

/-- A continuously chosen genuine normal form descends to the actual
varying-length marked quotient near any normalized axial pair. -/
theorem actual_totalMarkedFricke_local_section_of_normalized_pair
    (ρ₀ : TotalRepresentation P Z) (a b : Deck R.val) (hB : IsAxial (ρ₀.val.2.hom b))
    (hNorm : ∃ σ : TotalRepresentation P Z,
      totalMarkedProjection P Z σ = totalMarkedProjection P Z ρ₀ ∧
        ActualTotalFrickePairNormalized P Z a b σ) :
    ∃ (U : Set (TotalMarkedClass P Z)) (f : TotalMarkedClass P Z → TotalRepresentation P Z),
      IsOpen U ∧ totalMarkedProjection P Z ρ₀ ∈ U ∧ ContinuousOn f U ∧
        ∀ x ∈ U, totalMarkedProjection P Z (f x) = x := by
  classical
  let p := totalMarkedProjection P Z
  have hQ : IsQuotientMap p := isQuotientMap_quot_mk
  let U : Set (TotalMarkedClass P Z) :=
    {x | ∃ σ : TotalRepresentation P Z, p σ = x ∧
      IsAxial (σ.val.2.hom b) ∧ ActualTotalFrickePairNormalized P Z a b σ}
  have hU₀ : p ρ₀ ∈ U := by
    obtain ⟨σ, hσ, hNor⟩ := hNorm
    exact ⟨σ, hσ, (total_axial_word_iff_of_marked_eq P Z b σ ρ₀ hσ).mpr hB, hNor⟩
  have hLocal (ρ : TotalRepresentation P Z) (hρ : p ρ ∈ U) :=
    actual_totalFrickePairNormalization_locally P Z ρ a b
      ((total_axial_word_iff_of_marked_eq P Z b hρ.choose ρ hρ.choose_spec.1).mp hρ.choose_spec.2.1)
      ⟨hρ.choose, hρ.choose_spec.1, hρ.choose_spec.2.2⟩
  have hUOpen : IsOpen U := by
    apply hQ.isCoinducing.isOpen_preimage.mp
    rw [isOpen_iff_mem_nhds]
    intro ρ hρ
    obtain ⟨F, _, hF⟩ := hLocal ρ hρ
    have hAx : IsAxial (ρ.val.2.hom b) :=
      (total_axial_word_iff_of_marked_eq P Z b hρ.choose ρ hρ.choose_spec.1).mp hρ.choose_spec.2.1
    have hNear : {x : TotalRepresentation P Z | IsAxial (x.val.2.hom b)} ∈ 𝓝 ρ :=
      (isOpen_total_actual_axial_word P Z b).mem_nhds hAx
    filter_upwards [hF, hNear] with x hX hAxX
    exact ⟨F x, hX.1, (total_axial_word_iff_of_marked_eq P Z b (F x) x hX.1).mpr hAxX, hX.2⟩
  let f (x : TotalMarkedClass P Z) : TotalRepresentation P Z :=
    if hx : x ∈ U then hx.choose else ρ₀
  have hf (x : TotalMarkedClass P Z) (hx : x ∈ U) :
      p (f x) = x ∧ IsAxial ((f x).val.2.hom b) ∧
        ActualTotalFrickePairNormalized P Z a b (f x) := by
    simpa only [f, dite_eq_left hx] using hx.choose_spec
  refine ⟨U, f, hUOpen, hU₀, continuousOn_iff_continuous_domRestrict.mpr ?_,
    fun x hx => (hf x hx).1⟩
  apply (hQ.restrictPreimage_isOpen hUOpen).continuous_iff.mpr
  change Continuous (fun ρ : p ⁻¹' U => f (p ρ.val))
  apply continuous_iff_continuousAt.mpr
  intro ρ
  obtain ⟨F, hF, hNear⟩ := hLocal ρ.val ρ.property
  have hCont : ContinuousAt (fun x : p ⁻¹' U => F x.val) ρ :=
    hF.comp' continuous_subtype_val.continuousAt
  apply hCont.congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually hNear] with x hx
  exact actual_totalFrickePairNormalized_unique P Z a b (F x.val) (f (p x.val))
    hx.2 (hf (p x.val) x.property).2.2 (hx.1.trans (hf (p x.val) x.property).1.symm)

/-- Every compact set in the actual total marked Fricke quotient has a
compact lift in the original representation space with the same lengths. -/
theorem exists_compact_actual_totalMarkedFricke_lift
    [RegularSpace (TotalMarkedClass P Z)] (K : Set (TotalMarkedClass P Z)) (hK : IsCompact K) :
    ∃ A : Set (TotalRepresentation P Z), IsCompact A ∧ K ⊆ totalMarkedProjection P Z '' A := by
  apply exists_compact_representatives_of_local_sections (totalMarkedProjection P Z) ?_ K hK
  intro x
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  let L := ρ.val.1
  let r : BorderedWP.MarkedRepresentation P L.val := ⟨ρ.val.2, ρ.property⟩
  obtain ⟨a, b, hb, s, hs, hNorm⟩ := actual_marked_fricke_normalized_pair_exists r
  let σ : TotalRepresentation P Z := ⟨(L, s.val), s.property⟩
  have hσ : totalMarkedProjection P Z σ = totalMarkedProjection P Z ρ := by
    change markedSlice P L (BorderedWP.toMarkedClass s) =
      markedSlice P L (BorderedWP.toMarkedClass r)
    exact congrArg (markedSlice P L) hs
  exact actual_totalMarkedFricke_local_section_of_normalized_pair P Z ρ a b hb ⟨σ, hσ, hNorm⟩

end WP.V5.Local.BorderedSource
