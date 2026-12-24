import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceEtale
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSliceUnramified

/-! Infinitesimal lifting at complex points, tested on one-dimensional small extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

variable {X Y : Scheme.{0}}

/-- The existence part of the small extension test, prior to rigidification. -/
def Condition (p : X ⟶ Y) (q : Y ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∀ {A : Type} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ), ρ.comp σ = RingHom.id ℂ →
    ∀ x : A, x ≠ 0 → x ∈ IsLocalRing.maximalIdeal A →
      (∀ b ∈ IsLocalRing.maximalIdeal A, b * x = 0) →
      ∀ (s : Spec (CommRingCat.of A) ⟶ Y), s ≫ q = Spec.map (CommRingCat.ofHom σ) →
        ∀ z : Spec (CommRingCat.of (A ⧸ Ideal.span {x})) ⟶ X,
          z ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {x}))) ≫ s →
          ∃ t : Spec (CommRingCat.of A) ⟶ X,
            t ≫ p = s ∧ Spec.map (CommRingCat.ofHom
              (Ideal.Quotient.mk (Ideal.span {x}))) ≫ t = z

variable {Z : Scheme.{0}} {p : X ⟶ Y} {q : Y ⟶ Spec (CommRingCat.of ℂ)}

theorem Condition.source (h : Condition p q) (i : Z ⟶ X) [IsOpenImmersion i] :
    Condition (i ≫ p) q := by
  intro A _ _ _ σ ρ he x hx hxm hk s hs z hz
  let I := Ideal.span ({x} : Set A)
  let j := sp (Ideal.Quotient.mk I)
  obtain ⟨t, ht, ht'⟩ := h σ ρ he x hx hxm hk s hs (z ≫ i)
    ((Category.assoc _ _ _).trans hz)
  let _ : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr
    ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)).trans_lt
      (IsLocalRing.maximalIdeal.isMaximal A).lt_top).ne
  let _ : IsLocalRing (A ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let w := IsLocalRing.closedPoint (A ⧸ I)
  have hr : Set.range t ⊆ Set.range i := by
    let _ : Subsingleton (Spec (CommRingCat.of A)) :=
      Ring.KrullDimLE.subsingleton_primeSpectrum A
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (j w)]
    exact ⟨z w, congrArg (fun f => f w) ht'.symm⟩
  let v := IsOpenImmersion.lift i t hr
  have hv : v ≫ i = t := IsOpenImmersion.lift_fac _ _ _
  refine ⟨v, ?_, ?_⟩
  · rw [← Category.assoc, hv, ht]
  apply (cancel_mono i).mp
  rw [Category.assoc, hv, ht']

theorem Condition.lifts {R S : Type} [CommRing R] [CommRing S]
    {a : R →+* S} {c : ℂ →+* R} (h : Condition (sp a) (sp c)) : Lifts a c := by
  intro A _ _ _ s ρ he x hx hxm hk z hz
  let r := Ideal.Quotient.mk (Ideal.span {x})
  have hw : sp z ≫ sp a = sp r ≫ sp s := by rw [← sp_comp, hz, sp_comp]
  obtain ⟨t, ht, ht'⟩ := h (s.comp c) ρ he x hx hxm hk (sp s)
    (sp_comp _ _).symm (sp z) hw
  let b := (Spec.preimage t).hom
  have hb : sp b = t := Spec.map_preimage t
  refine ⟨b, sp_inj ?_, sp_inj ?_⟩
  · rw [sp_comp, hb, ht]
  rw [sp_comp, hb, ht']

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
