import Papers.WP.Proof.AlgebraicGeometry.ActualConicMarkedGlobalLift

/-! A relative morphism over a square-zero extension that is Cartesian on the closed part. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

variable {U V W X Y H H' : Scheme.{0}}

variable {T S : Scheme.{0}}

private theorem iso_on_base {g : X ⟶ Y} {q : Y ⟶ S} {i : T ⟶ S}
    {j : U ⟶ X} {p : U ⟶ T} (h : IsPullback j p (g ≫ q) i)
    (k : IsPullback (j ≫ g) p q i) : IsIso (actualBaseChangedRelativeMap g q i) := by
  have he : h.isoPullback.hom ≫ actualBaseChangedRelativeMap g q i = k.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, actualBaseChangedRelativeMap_fst, ← Category.assoc,
        h.isoPullback_hom_fst, k.isoPullback_hom_fst]
    rw [Category.assoc, actualBaseChangedRelativeMap_snd,
      h.isoPullback_hom_snd, k.isoPullback_hom_snd]
  rw [← (h.isoPullback.inv_comp_eq).mpr he.symm]
  infer_instance

private theorem iso_on_composite {g : X ⟶ Y} {q : Y ⟶ S} {i : T ⟶ S}
    {j : U ⟶ X} {p : U ⟶ T} (h : IsPullback j p (g ≫ q) i)
    (k : IsPullback (j ≫ g) p q i) (s : V ⟶ T) :
    IsIso (actualBaseChangedRelativeMap g q (s ≫ i)) := by
  let r := IsPullback.of_hasPullback p s
  have hs := r.paste_horiz h
  have ht := r.paste_horiz k
  rw [← Category.assoc] at ht
  exact iso_on_base hs ht

/-- Properness and finite presentation let us recognize the global isomorphism
from the common square on the closed part, with an arbitrary nonreduced base. -/
theorem iso_from_closed_square {A : Type} [CommRing A] {e : A} (he : e * e = 0)
    {g : X ⟶ Y} {q : Y ⟶ Spec (CommRingCat.of A)} [IsProper (g ≫ q)] [IsProper q]
    [Flat (g ≫ q)] [LocallyOfFinitePresentation (g ≫ q)]
    {j : U ⟶ X} {p : U ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback j p (g ≫ q) (cut e)) (k : IsPullback (j ≫ g) p q (cut e)) :
    IsIso g := by
  apply actualProperRelativeMap_isIso_of_fibreIsos g q
  intro s
  rw [← actualBaseChangedRelativeMap_fromSpecResidueField]
  let y := (Spec (CommRingCat.of A)).fromSpecResidueField s
  let u := (Spec.preimage y).hom
  have hu : ∀ a ∈ Ideal.span {e}, u a = 0 := by
    intro a ha
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hz : u e = 0 := by
      apply sq_eq_zero_iff.mp
      rw [pow_two, ← map_mul, he, map_zero]
    rw [map_mul, hz, zero_mul]
  let l := Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ u hu))
  have hl : l ≫ cut e = y := by
    unfold l cut
    rw [← Spec.map_comp]
    apply Eq.trans _ (Spec.map_preimage y)
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk _ u hu)
  change IsIso (actualBaseChangedRelativeMap g q y)
  rw [← hl]
  exact iso_on_composite h k _

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
