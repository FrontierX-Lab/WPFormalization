import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneTripleTransport

/-! Actual relative determinant frames near complex points of stable affine families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {R T D : Type} [CommRing R] [CommRing T] [CommRing D]
variable {S W : Scheme.{0}} {g n d r : ℕ}


variable {F G H : StableMarkedCurveFamily S g n}

local notation "ground" => Spec (CommRingCat.of ℂ)

theorem near_complex [Algebra ℂ R] (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (hr : 2 < 2 * g + n) (z : ground ⟶ Spec (CommRingCat.of R)) :
    ∃ (W : Scheme.{0}) (j : W ⟶ Spec (CommRingCat.of R)) (_ : IsOpenImmersion j)
      (w : ground ⟶ W), w ≫ j = z ∧ Nonempty (TripleFrame (cartesianStableFamily F j)) := by
  obtain ⟨a,s,w,h,⟨x⟩⟩ := exists_openTriple F hr z
  let p := Spec.algebraMap R (Localization.Away a)
  let q := Spec.algebraMap (Localization.Away a) (Localization.Away s)
  let _ : IsOpenImmersion p :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of R) a
  let _ : IsOpenImmersion q :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (Localization.Away a)) s
  have hu : IsUnit ((Spec.preimage q).hom s) := by
    unfold q Spec.algebraMap
    rw [Spec.preimage_map]
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away s) s
  exact ⟨_,q ≫ p,inferInstance,w,h,⟨(x.frame q hu).move
    ((cartesianStableFamilyComposition p q).app F)⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
