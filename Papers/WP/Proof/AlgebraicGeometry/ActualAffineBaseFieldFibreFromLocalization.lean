import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Every original field fibre of an affine-base scheme is the original field fibre
of its restriction to a maximal localization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

/-- An original field base change factors through an actual maximal localization, with its
original Cartesian field fibre preserved. -/
theorem actualAffineBase_fieldFibreFromLocalization :
    ∃ m : Ideal R, ∃ hm : m.IsMaximal,
      letI : m.IsMaximal := hm
      let a := Spec.algebraMap R (Localization.AtPrime m)
      ∃ z : Spec (CommRingCat.of K) ⟶
        Spec (CommRingCat.of (Localization.AtPrime m)),
        Nonempty (pullback (pullback.snd q a) z ≅ pullback q y) := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective y
  obtain ⟨m, hm, hLess⟩ := Ideal.exists_le_maximal (RingHom.ker φ.hom) (RingHom.ker_ne_top φ.hom)
  let _ : m.IsMaximal := hm
  let A := Localization.AtPrime m
  let a := Spec.algebraMap R A
  have hUnit (x : m.primeCompl) : IsUnit (φ.hom x.val) := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    exact x.property (hLess h)
  let z := Spec.map (CommRingCat.ofHom (IsLocalization.lift (S := A) hUnit))
  have hz : z ≫ a = Spec.map φ := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (IsLocalization.lift_comp hUnit)
  exact ⟨m, hm, z, ⟨pullbackLeftPullbackSndIso q a z ≪≫ pullback.congrHom rfl hz⟩⟩

/-- Geometrically reduced fibres descend from the original maximal local base restrictions. -/
theorem actualAffineBase_geometricallyReduced_of_localizations
    (h : ∀ (m : Ideal R) [m.IsMaximal],
      GeometricallyReduced (pullback.snd q (Spec.algebraMap R (Localization.AtPrime m)))) :
    GeometricallyReduced q := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro L _ z
  obtain ⟨m, hm, w, ⟨E⟩⟩ := actualAffineBase_fieldFibreFromLocalization q z
  let _ : m.IsMaximal := hm
  let f := pullback.snd q (Spec.algebraMap R (Localization.AtPrime m))
  let _ : GeometricallyReduced f := h m
  let _ : IsReduced (pullback f w) :=
    GeometricallyReduced.geometrically_isReduced _ _ _ (IsPullback.of_hasPullback f w)
  exact isReduced_of_isOpenImmersion E.inv

end WP.AlgebraicGeometry.MarkedCurves
