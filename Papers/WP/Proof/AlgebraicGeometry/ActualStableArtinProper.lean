import Papers.WP.Proof.AlgebraicGeometry.ActualStableArtinSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFieldFibres

/-! Properness and geometric fibres after lifting a curve over a nilpotent thickening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open WP.Geometry.Prestable

variable {X Y S T : Scheme.{0}} {g n : ℕ}

/-- A closed subscheme with the same underlying space detects properness
once local finite type is known. This also supplies separatedness. -/
theorem proper_of_thickening (a : Y ⟶ X) [Surjective a] [IsClosedImmersion a]
    (p : X ⟶ S) [LocallyOfFiniteType p] [IsProper (a ≫ p)] : IsProper p := by
  let f := a ≫ p
  let b := pullback.map f f p p a a (𝟙 S)
    (show a ≫ p = f ≫ 𝟙 S from (Category.comp_id _).symm)
    (show a ≫ p = f ≫ 𝟙 S from (Category.comp_id _).symm)
  have : IsClosedImmersion b := MorphismProperty.pullbackMap (P := @IsClosedImmersion)
    (inferInstance : IsClosedImmersion a) (inferInstance : IsClosedImmersion a) rfl rfl
  have hb : a ≫ pullback.diagonal p = pullback.diagonal f ≫ b := by
    apply pullback.hom_ext <;> simp [b]
  have : IsClosedImmersion (a ≫ pullback.diagonal p) := by rw [hb]; infer_instance
  have : UniversallyClosed (pullback.diagonal p) :=
    UniversallyClosed.of_comp_surjective a (pullback.diagonal p)
  have : IsSeparated p := (isSeparated_iff p).mpr
    (IsClosedImmersion.of_isPreimmersion _ (pullback.diagonal p).isClosedMap.isClosed_range)
  have : UniversallyClosed p := UniversallyClosed.of_comp_surjective a p
  exact ⟨⟩

variable {A : Type} [CommRing A] {I : Ideal A}

theorem field_factor (hI : I ^ 2 = ⊥) {K : Type} [Field K]
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    ∃ v, v ≫ sp (Ideal.Quotient.mk I) = y := by
  let f := (Spec.preimage y).hom
  have h : I ≤ RingHom.ker f := by
    intro x hx
    have hx' : x ^ 2 = 0 := by
      have : x ^ 2 ∈ I ^ 2 := Ideal.pow_mem_pow hx 2
      rwa [hI, Ideal.mem_bot] at this
    exact RingHom.mem_ker.mpr (isNilpotent_iff_eq_zero.mp ⟨2, by rw [← map_pow, hx', map_zero]⟩)
  let v := Ideal.Quotient.lift I f h
  refine ⟨sp v, ?_⟩
  rw [← sp_comp]
  exact Spec.map_preimage _

theorem lift_fibres (hI : I ^ 2 = ⊥)
    (D : StableMarkedCurveFamily (Spec (CommRingCat.of (A ⧸ I))) g n)
    {p : X ⟶ Spec (CommRingCat.of A)} {a : D.prestable.curve ⟶ X}
    (h : IsPullback a D.prestable.projection p (sp (Ideal.Quotient.mk I)))
    {K : Type} [Field K] (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A)) :
    Nonempty (PrestableFieldFibre (pullback.snd p y) g) := by
  obtain ⟨v, rfl⟩ := field_factor hI y
  have e := (IsPullback.of_hasPullback D.prestable.projection v).paste_horiz h
  exact ⟨prestableFieldFibre_of_iso (D.prestable.geometricFibres K v) e.isoPullback.symm
    (by
      apply (cancel_epi e.isoPullback.hom).mp
      rw [Iso.symm_hom, Iso.hom_inv_id_assoc, e.isoPullback_hom_snd])⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
