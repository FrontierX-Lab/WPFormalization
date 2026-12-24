import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.LocalMarkedFrickeNormalization
import Mathlib.Topology.LocalAtTarget

/-! The actual open marked Fricke quotient has continuous local sections
on the genuine normalization domains of original pairs of deck words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedWP WP.V5.Spectral.PantsConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private theorem axial_word_iff_of_actual_marked_class_eq (b : Deck R.val)
    (ρ σ : MarkedRepresentation P L) (h : toMarkedClass ρ = toMarkedClass σ) :
    IsAxial (ρ.val.hom b) ↔ IsAxial (σ.val.hom b) := by
  obtain ⟨c,hc⟩ := conjugate_of_marked_class_eq ρ σ h
  have he : σ.val.hom b = c⁻¹ * ρ.val.hom b * (c⁻¹)⁻¹ := by
    simpa only [inv_inv] using hc b
  rw [he,SupportConjugation.isAxial_conjugate_iff]

set_option maxHeartbeats 1500000 in
-- The continuous descended section uses the same fixed-length actual quotient throughout.
/-- An axial normalized pair at the base point gives a continuous local
section through the original marked Fricke quotient. -/
theorem actual_marked_fricke_local_section_of_normalized_pair
    (ρ₀ : MarkedRepresentation P L) (a b : Deck R.val)
    (hB : IsAxial (ρ₀.val.hom b))
    (hNorm : ∃ σ : MarkedRepresentation P L, toMarkedClass σ = toMarkedClass ρ₀ ∧
      ActualMarkedFrickePairNormalized a b σ) :
    ∃ (U : Set (MarkedClass P L)) (f : MarkedClass P L → MarkedRepresentation P L),
      IsOpen U ∧ toMarkedClass ρ₀ ∈ U ∧ ContinuousOn f U ∧
        ∀ x ∈ U, toMarkedClass (f x) = x := by
  classical
  let p : MarkedRepresentation P L → MarkedClass P L := toMarkedClass
  have hQ : IsQuotientMap p := isQuotientMap_quot_mk
  have hOQ : IsOpenQuotientMap p :=
    .of_isOpenMap_isQuotientMap isOpenMap_toMarkedClass hQ
  let U : Set (MarkedClass P L) :=
    {x | ∃ σ : MarkedRepresentation P L, p σ = x ∧
      IsAxial (σ.val.hom b) ∧ ActualMarkedFrickePairNormalized a b σ}
  have hU₀ : p ρ₀ ∈ U := by
    obtain ⟨σ,hσ,hNor⟩ := hNorm
    exact ⟨σ,hσ,(axial_word_iff_of_actual_marked_class_eq b σ ρ₀ hσ).mpr hB,hNor⟩
  have hLocal (ρ : MarkedRepresentation P L) (hρ : p ρ ∈ U) :=
    actual_marked_fricke_pair_normalization_locally ρ a b
      ((axial_word_iff_of_actual_marked_class_eq b hρ.choose ρ hρ.choose_spec.1).mp hρ.choose_spec.2.1)
      ⟨hρ.choose,hρ.choose_spec.1,hρ.choose_spec.2.2⟩
  have hUOpen : IsOpen U := by
    apply hQ.isCoinducing.isOpen_preimage.mp
    rw [isOpen_iff_mem_nhds]
    intro ρ hρ
    obtain ⟨F,_,hF⟩ := hLocal ρ hρ
    have hAx : IsAxial (ρ.val.hom b) :=
      (axial_word_iff_of_actual_marked_class_eq b hρ.choose ρ hρ.choose_spec.1).mp hρ.choose_spec.2.1
    have hBAx : {x : MarkedRepresentation P L | IsAxial (x.val.hom b)} ∈ 𝓝 ρ :=
      (isOpen_actual_marked_fricke_axial_word b).mem_nhds hAx
    filter_upwards [hF,hBAx] with x hx hxb
    exact ⟨F x,hx.1,(axial_word_iff_of_actual_marked_class_eq b (F x) x hx.1).mpr hxb,hx.2⟩
  let f (x : MarkedClass P L) : MarkedRepresentation P L :=
    if hx : x ∈ U then hx.choose else ρ₀
  have hf (x : MarkedClass P L) (hx : x ∈ U) :
      p (f x) = x ∧ IsAxial ((f x).val.hom b) ∧ ActualMarkedFrickePairNormalized a b (f x) := by
    simpa only [f,dite_eq_left hx] using hx.choose_spec
  refine ⟨U,f,hUOpen,hU₀,continuousOn_iff_continuous_domRestrict.mpr ?_,fun x hx => (hf x hx).1⟩
  apply (hOQ.restrictPreimage U).isQuotientMap.continuous_iff.mpr
  change Continuous (fun ρ : p ⁻¹' U => f (p ρ.val))
  apply continuous_iff_continuousAt.mpr
  intro ρ
  obtain ⟨F,hF,hNear⟩ := hLocal ρ.val ρ.property
  have hCont : ContinuousAt (fun x : p ⁻¹' U => F x.val) ρ :=
    hF.comp' continuous_subtype_val.continuousAt
  apply hCont.congr
  filter_upwards [continuous_subtype_val.continuousAt.eventually hNear] with x hx
  exact actual_marked_fricke_pair_normalized_unique a b (F x.val) (f (p x.val))
    hx.2 (hf (p x.val) x.property).2.2 (hx.1.trans (hf (p x.val) x.property).1.symm)

end WP.V5.Local.BorderedSource
