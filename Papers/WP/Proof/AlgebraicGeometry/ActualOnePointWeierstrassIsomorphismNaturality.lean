import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassRepresentableIsomorphisms
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassMarkedUnitNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualWeierstrassRescaleCoordinateRingNaturality

/-! The Laurent isomorphism algebra evaluates to the actual marked arrow under scalar change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  (A B A' B' : R)

private abbrev Q := actualWeierstrassRescaleCoordinateRing A B A' B'

/-- Evaluation of the actual affine isomorphism ring uses the same projective
rescaling as its original marked arrow. -/
theorem actualWeierstrassRescaleCoordinateRing_markedIsoEquiv_realises
    (f : Q A B A' B' →ₐ[R] S) (h₂ : IsUnit (2 : S)) (h₃ : IsUnit (3 : S)) :
    RealisesMarkedCubicIso
      (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' h₂ h₃ f)
      ((actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' f).val) := by
  let u := actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' f
  exact ⟨u.property.1, u.property.2, rfl⟩

/-- On the actual marked isomorphism scheme, pulling back the arrow and evaluating
the composed coefficient map give the same original rescaling unit. -/
theorem actualWeierstrassRescaleCoordinateRing_markedIsoEquiv_naturality_unit
    (g : S →ₐ[R] T) (f : Q A B A' B' →ₐ[R] S)
    (h₂ : IsUnit (2 : S)) (h₃ : IsUnit (3 : S))
    (k₂ : IsUnit (2 : T)) (k₃ : IsUnit (3 : T)) :
    let _ : Algebra S T := g.toRingHom.toAlgebra
    originalMarkedCubicIsoUnit
      (markedCubicIsoScalarChange (S := T)
        (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' h₂ h₃ f)) k₂ k₃ =
      originalMarkedCubicIsoUnit
        (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' k₂ k₃ (g.comp f))
        k₂ k₃ := by
  let : Algebra S T := g.toRingHom.toAlgebra
  let e := actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' h₂ h₃ f
  let e' := actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' k₂ k₃ (g.comp f)
  let u := actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' f
  let v := actualWeierstrassRescaleCoordinateRing_homEquiv A B A' B' (g.comp f)
  have he : originalMarkedCubicIsoUnit e h₂ h₃ = u.val :=
    originalMarkedCubicIsoUnit_eq h₂ h₃
      (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv_realises A B A' B' f h₂ h₃)
  have he' : originalMarkedCubicIsoUnit e' k₂ k₃ = v.val :=
    originalMarkedCubicIsoUnit_eq k₂ k₃
      (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv_realises A B A' B'
        (g.comp f) k₂ k₃)
  have huv : v.val = u.val.map g.toMonoidHom :=
    congrArg Subtype.val
      (actualWeierstrassRescaleCoordinateRing_homEquiv_naturality A B A' B' g f)
  change originalMarkedCubicIsoUnit (markedCubicIsoScalarChange (S := T) e) k₂ k₃ =
    originalMarkedCubicIsoUnit e' k₂ k₃
  rw [originalMarkedCubicIsoUnit_scalarChange e h₂ h₃ k₂ k₃, he, he']
  exact huv.symm

section SameCoefficients

variable {K : Type} [CommRing K] {a b a' b' : K}

/-- The unique weight recovers the entire original arrow for fixed source and target. -/
theorem originalMarkedCubicIsoUnit_injective (h₂ : IsUnit (2 : K)) (h₃ : IsUnit (3 : K)) :
    Function.Injective (fun e : MarkedCubicIso K a b a' b' =>
      originalMarkedCubicIsoUnit e h₂ h₃) := by
  intro e f h
  change originalMarkedCubicIsoUnit e h₂ h₃ = originalMarkedCubicIsoUnit f h₂ h₃ at h
  obtain ⟨_, _, he⟩ := originalMarkedCubicIsoUnit_realises e h₂ h₃
  have hf' : RealisesMarkedCubicIso f (originalMarkedCubicIsoUnit e h₂ h₃) := by
    rw [h]
    exact originalMarkedCubicIsoUnit_realises f h₂ h₃
  obtain ⟨_, _, hf⟩ := hf'
  exact he.symm.trans hf

end SameCoefficients

section CoefficientTransport

variable {K : Type} [CommRing K] {a b a' b' c d c' d' : K}

/-- Transport the original marked arrow through equalities of its four coefficients. -/
def originalMarkedCubicIsoCongr (hA : a = c) (hB : b = d) (hA' : a' = c') (hB' : b' = d') :
    MarkedCubicIso K a b a' b' ≃ MarkedCubicIso K c d c' d' := by
  subst c d c' d'
  exact Equiv.refl _

/-- Coefficient transport leaves the unit of the same actual arrow unchanged. -/
theorem originalMarkedCubicIsoUnit_congr (hA : a = c) (hB : b = d) (hA' : a' = c')
    (hB' : b' = d') (e : MarkedCubicIso K a b a' b')
    (h₂ : IsUnit (2 : K)) (h₃ : IsUnit (3 : K)) :
    originalMarkedCubicIsoUnit (originalMarkedCubicIsoCongr hA hB hA' hB' e) h₂ h₃ =
      originalMarkedCubicIsoUnit e h₂ h₃ := by
  subst c d c' d'
  rfl

end CoefficientTransport

/-- The original projective marked arrows agree after the actual scalar change and its coefficient
identifications. -/
theorem actualWeierstrassRescaleCoordinateRing_markedIsoEquiv_naturality
    (g : S →ₐ[R] T) (f : Q A B A' B' →ₐ[R] S)
    (h₂ : IsUnit (2 : S)) (h₃ : IsUnit (3 : S))
    (k₂ : IsUnit (2 : T)) (k₃ : IsUnit (3 : T)) :
    originalMarkedCubicIsoCongr (g.commutes A) (g.commutes B) (g.commutes A') (g.commutes B')
      (markedCubicIsoScalarChangeOfHom g.toRingHom
        (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' h₂ h₃ f)) =
      actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' k₂ k₃ (g.comp f) := by
  let e := actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' h₂ h₃ f
  let e' := actualWeierstrassRescaleCoordinateRing_markedIsoEquiv A B A' B' k₂ k₃ (g.comp f)
  let e₀ := markedCubicIsoScalarChangeOfHom g.toRingHom e
  apply originalMarkedCubicIsoUnit_injective k₂ k₃
  change originalMarkedCubicIsoUnit
        (originalMarkedCubicIsoCongr (g.commutes A) (g.commutes B) (g.commutes A')
          (g.commutes B') e₀) k₂ k₃ = originalMarkedCubicIsoUnit e' k₂ k₃
  have hC := originalMarkedCubicIsoUnit_congr
    (g.commutes A) (g.commutes B) (g.commutes A') (g.commutes B') e₀ k₂ k₃
  exact hC.trans (actualWeierstrassRescaleCoordinateRing_markedIsoEquiv_naturality_unit
    A B A' B' g f h₂ h₃ k₂ k₃)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
