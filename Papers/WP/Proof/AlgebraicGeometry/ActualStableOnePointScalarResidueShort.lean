import Papers.WP.Proof.AlgebraicGeometry.ActualShortCubicResidueCoefficientLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarModelImageFamilies
import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointFieldMarkedShortModel
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartRescaleReadout

/-! Short charts at the residue points of the actual finite coefficient model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

open WeierstrassProjective

private abbrev specRing (A : Type) [CommRing A] := Spec (CommRingCat.of A)

private def actualScalarResidueRingHom {A : Type} [CommRing A] (x : PrimeSpectrum A) :
    A →+* (specRing A).residueField x :=
  (Scheme.Spec.residueFieldIso (CommRingCat.of A) x).inv.hom.comp
    (algebraMap A x.asIdeal.ResidueField)

private theorem actualScalarResidueRingHom_spec {A : Type} [CommRing A] (x : PrimeSpectrum A) :
    Spec.map (CommRingCat.ofHom (actualScalarResidueRingHom x)) =
      (specRing A).fromSpecResidueField x := by
  exact (Spec.map_comp _ _).trans
    (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of A) x)

private theorem actualScalarResidueRingHom_apply_eq_zero {A : Type} [CommRing A]
    (x : PrimeSpectrum A) (a : A) (ha : a ∈ x.asIdeal) : actualScalarResidueRingHom x a = 0 := by
  rw [actualScalarResidueRingHom, RingHom.comp_apply,
    Ideal.algebraMap_residueField_eq_zero.mpr ha, map_zero]

private theorem actualScalarResidueShort_coefficients {A : Type} [CommRing A] (x : PrimeSpectrum A)
    (a b : (specRing A).residueField x) (hn : a ≠ 0 ∨ b ≠ 0) :
    ∃ (A₀ B₀ : A) (u : ((specRing A).residueField x)ˣ),
      (u : (specRing A).residueField x) ^ 4 * a = actualScalarResidueRingHom x A₀ ∧
      (u : (specRing A).residueField x) ^ 6 * b = actualScalarResidueRingHom x B₀ ∧
      (A₀ ∉ x.asIdeal ∨ B₀ ∉ x.asIdeal) := by
  let E := Scheme.Spec.residueFieldIso (CommRingCat.of A) x
  have hInv (z : (specRing A).residueField x) : E.inv (E.hom z) = z := by
    simp
  have hInj : Function.Injective E.hom := Function.LeftInverse.injective hInv
  obtain ⟨A₀, B₀, u, hA, hB, _⟩ := exists_actualShortCubicResidueCoefficientLift x.asIdeal
    (E.hom a) (E.hom b)
    (hn.imp (fun h => by simpa using hInj.ne h) (fun h => by simpa using hInj.ne h))
  let v := u.map E.inv.hom.toMonoidHom
  have hA₀ : (v : (specRing A).residueField x) ^ 4 * a = actualScalarResidueRingHom x A₀ := by
    have h := congrArg (fun z => E.inv.hom z) hA
    change E.inv.hom ((u : x.asIdeal.ResidueField) ^ 4 * E.hom a) =
      E.inv.hom (algebraMap A x.asIdeal.ResidueField A₀) at h
    rw [map_mul, map_pow] at h
    change (E.inv.hom (u : x.asIdeal.ResidueField)) ^ 4 * a =
      E.inv.hom (algebraMap A x.asIdeal.ResidueField A₀)
    rw [show E.inv.hom (E.hom a) = a from hInv a] at h
    exact h
  have hB₀ : (v : (specRing A).residueField x) ^ 6 * b = actualScalarResidueRingHom x B₀ := by
    have h := congrArg (fun z => E.inv.hom z) hB
    change E.inv.hom ((u : x.asIdeal.ResidueField) ^ 6 * E.hom b) =
      E.inv.hom (algebraMap A x.asIdeal.ResidueField B₀) at h
    rw [map_mul, map_pow] at h
    change (E.inv.hom (u : x.asIdeal.ResidueField)) ^ 6 * b =
      E.inv.hom (algebraMap A x.asIdeal.ResidueField B₀)
    rw [show E.inv.hom (E.hom b) = b from hInv b] at h
    exact h
  refine ⟨A₀, B₀, v, hA₀, hB₀, hn.imp (fun ha h => ?_) (fun hb h => ?_)⟩
  · exact (mul_ne_zero (pow_ne_zero _ v.ne_zero) ha)
      (hA₀.trans (actualScalarResidueRingHom_apply_eq_zero x A₀ h))
  · exact (mul_ne_zero (pow_ne_zero _ v.ne_zero) hb)
      (hB₀.trans (actualScalarResidueRingHom_apply_eq_zero x B₀ h))

variable {A : Type} [CommRing A] [Algebra ℚ A] {T X : Scheme.{0}}

set_option maxHeartbeats 1600000 in
-- The actual residue component and its two Cartesians are compared over the same point.
/-- Over a residue point of the actual model coming from the original base,
the original marked fibre is the actual short cubic, with both coefficients
defined over the model and one a unit at this residue point. -/
theorem exists_actualStableOnePointScalarModel_atImageShort
    (F : StableMarkedCurveFamily T 1 1) (q : T ⟶ specRing A) (p : X ⟶ specRing A)
    [IsProper p] [Flat p] [LocallyOfFinitePresentation p] (hp : HasActualNodalFieldFibres p)
    (E : F.prestable.curve ≅ pullback q p) (hE : E.hom ≫ pullback.fst _ _ = F.prestable.projection)
    (m : Fin 1 → (specRing A ⟶ X)) (hm : ∀ j, m j ≫ p = 𝟙 _)
    (hRead : ∀ j, F.prestable.marks j ≫ E.hom ≫ pullback.snd _ _ = q ≫ m j)
    (hD : Pairwise fun j k => Disjoint (Set.range (m j)) (Set.range (m k)))
    (hSm : ∀ j, Nonempty (SmoothSectionNeighbourhood p (m j))) (x : PrimeSpectrum A)
    (hx : x ∈ Set.range q) :
    let y := (specRing A).fromSpecResidueField x
    ∃ A₀ B₀ : A, (A₀ ∉ x.asIdeal ∨ B₀ ∉ x.asIdeal) ∧
      Nonempty (MarkedFamilyIso (pullback.snd p y) (pullback.snd (toBase A A₀ B₀) y)
        (cartesianMarks p y m hm)
        (cartesianMarks (toBase A A₀ B₀) y (fun _ : Fin 1 => mark A A₀ B₀)
          (fun _ => mark_section A A₀ B₀))) := by
  let K := (specRing A).residueField x
  let : Algebra A K := (actualScalarResidueRingHom x).toAlgebra
  let : Algebra ℚ ((specRing A).residueField x) :=
    ((actualScalarResidueRingHom x).comp (algebraMap ℚ A)).toAlgebra
  let y := (specRing A).fromSpecResidueField x
  have hy : y (IsLocalRing.closedPoint K) = x := Scheme.fromSpecResidueField_apply _ _
  let G := actualStableScalarModel_fieldFamily_at_image F q p hp E hE m hm hRead hD hSm y
    (hy.symm ▸ hx)
  obtain ⟨a, b, e, he, hMark, hn⟩ :=
    exists_actualStableOnePointField_puncturedMarkedShortModel (K := K) G
  obtain ⟨A₀, B₀, u, hA, hB, hN⟩ := actualScalarResidueShort_coefficients x a b hn
  let h₁ : MarkedFamilyIso (pullback.snd p y) (toBase K a b) (cartesianMarks p y m hm)
      (fun _ => mark K a b) := ⟨e, he, fun j => by
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    exact hMark⟩
  let h₂ := projectiveRescaleMarkedCubicIso u hA hB
  let r := toBase A A₀ B₀
  let b₀ : Fin 1 → _ := fun _ => mark A A₀ B₀
  have hy' : Spec.map (CommRingCat.ofHom (algebraMap A K)) = y := actualScalarResidueRingHom_spec x
  let h₃ : MarkedFamilyIso (toBase K (algebraMap A K A₀) (algebraMap A K B₀))
      (pullback.snd r (Spec.map (CommRingCat.ofHom (algebraMap A K))))
      (fun _ => mark K (algebraMap A K A₀) (algebraMap A K B₀))
      (cartesianMarks r (Spec.map (CommRingCat.ofHom (algebraMap A K))) b₀
        (fun _ => mark_section A A₀ B₀)) :=
    ⟨projectiveCurveBaseChange A K A₀ B₀, projectiveCurveBaseChange_toBase A K A₀ B₀,
      fun _ => projectiveCurveBaseChange_mark A K A₀ B₀⟩
  have h₃' : MarkedFamilyIso (toBase K (algebraMap A K A₀) (algebraMap A K B₀))
      (pullback.snd r y) (fun _ => mark K (algebraMap A K A₀) (algebraMap A K B₀))
      (cartesianMarks r y b₀ (fun _ => mark_section A A₀ B₀)) := by
    rw [← hy']
    exact h₃
  exact ⟨A₀, B₀, hN, ⟨h₁.trans (h₂.trans h₃')⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
