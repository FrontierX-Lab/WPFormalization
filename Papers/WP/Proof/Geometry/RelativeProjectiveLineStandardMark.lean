import Papers.WP.Proof.Geometry.RelativeProjectiveLineThreeMarkRigidity
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSpecialPoints
import Papers.WP.Proof.AlgebraicGeometry.MarkedStableFamilies

/-! The arbitrary-ring two-chart rigidity preserves the original ordered
(0,1,infinity) sections of the actual scheme over an affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ProjectiveLineSpecialPoints
open scoped WP.Geometry.RelativeP1

namespace WP.Geometry.RelativeP1

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

/-- Both literal coordinate values one give the very same relative section. -/
theorem chartMark_one :
    chartMark K R ρ true 1 = chartMark K R ρ false 1 := by
  let e : LaurentPolynomial R →+* R := LaurentPolynomial.eval₂ (RingHom.id _) 1
  have hev (b : Bool) : e.comp (overlapRingMap R b) = evalRingHom (1 : R) := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro r
      change e (overlapRingMap R b (C r)) = _
      rw [overlapRingMap_C]
      exact (LaurentPolynomial.eval₂_C _ _ _).trans Polynomial.eval_C.symm
    · change e (overlapRingMap R b X) = _
      rw [overlapRingMap_X]
      cases b <;> simp [e, LaurentPolynomial.eval₂_T]
  have h := congrArg (fun f => Spec.map (CommRingCat.ofHom e) ≫ f) (overlap_square K R ρ)
  simp only [← Category.assoc, overlapMorphism, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    hev] at h
  exact h.symm

/-- An actual relative affine section maps to the prescribed original
field section under the whole scheme projection. -/
@[reassoc]
theorem chartMark_original (b : Bool) (x : K) :
    chartMark K R ρ b (coefficientMap K R ρ x) ≫ toLine K R ρ =
      basePoint K R ρ ≫ Spec.map (CommRingCat.ofHom (evalRingHom x)) ≫
        NonzeroProjectiveLine.linePolynomialChart K b := by
  rw [chartMark, Category.assoc, polynomialChart_original, ← Category.assoc,
    basePoint, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change (evalRingHom (coefficientMap K R ρ x)).comp
      (Polynomial.mapRingHom (coefficientMap K R ρ)) =
    (coefficientMap K R ρ).comp (evalRingHom x)
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro r
    change (Polynomial.map (coefficientMap K R ρ) (C r)).eval
      (coefficientMap K R ρ x) = coefficientMap K R ρ ((C r).eval x)
    rw [Polynomial.map_C, Polynomial.eval_C, Polynomial.eval_C]
  · change (Polynomial.map (coefficientMap K R ρ) X).eval
      (coefficientMap K R ρ x) = coefficientMap K R ρ (X.eval x)
    rw [Polynomial.map_X, Polynomial.eval_X, Polynomial.eval_X]

/-- The actual standard projective line over any base mapping to the
ground field, with the original ordered sections. -/
def originalRelativeMark {S : Scheme.{0}} (y : S ⟶ Spec (CommRingCat.of K)) (i : Fin 3) :
    S ⟶ pullback (NonzeroProjectiveLine.lineStructureMorphism K) y :=
  pullback.lift (y ≫ specialPoint K i) (𝟙 _) (by
    have h : specialPoint K i ≫ NonzeroProjectiveLine.lineStructureMorphism K = 𝟙 _ := by
      have hs (b : Bool) (x : K) : Spec.map (CommRingCat.ofHom (evalRingHom x)) ≫
          NonzeroProjectiveLine.linePolynomialChart K b ≫
            NonzeroProjectiveLine.lineStructureMorphism K = 𝟙 _ := by
        rw [NonzeroProjectiveLine.linePolynomialChart_ground, ← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext a
        exact Polynomial.eval_C
      fin_cases i
      · exact (Category.assoc _ _ _).trans (hs false 0)
      · exact (Category.assoc _ _ _).trans (hs false 1)
      · exact (Category.assoc _ _ _).trans (hs true 0)
    rw [Category.assoc, h, Category.comp_id, Category.id_comp])

/-- Each of the genuine standard sections agrees with its coordinate
description in the actual two-chart cover over the whole affine base. -/
theorem originalRelativeMark_charts (i : Fin 3) :
    originalRelativeMark K (basePoint K R ρ) i =
      (![chartMark K R ρ false 0, chartMark K R ρ false 1, chartMark K R ρ true 0] :
        Fin 3 → (Spec (CommRingCat.of R) ⟶ Line K R ρ)) i := by
  have heval (a : K) : (Polynomial.aeval a : K[X] →ₐ[K] K).toRingHom =
      Polynomial.evalRingHom a := Polynomial.coe_aeval_eq_evalRingHom a
  apply pullback.hom_ext
  · rw [originalRelativeMark, pullback.lift_fst]
    fin_cases i
    · change basePoint K R ρ ≫ affinePoint K 0 =
        chartMark K R ρ false 0 ≫ toLine K R ρ
      rw [affinePoint, heval]
      simpa [NonzeroProjectiveLine.linePolynomialChart] using
        (chartMark_original K R ρ false 0).symm
    · change basePoint K R ρ ≫ affinePoint K 1 =
        chartMark K R ρ false 1 ≫ toLine K R ρ
      rw [affinePoint, heval]
      simpa [NonzeroProjectiveLine.linePolynomialChart] using
        (chartMark_original K R ρ false 1).symm
    · change basePoint K R ρ ≫ infinityPoint K =
        chartMark K R ρ true 0 ≫ toLine K R ρ
      rw [infinityPoint, heval]
      simpa [NonzeroProjectiveLine.linePolynomialChart] using (chartMark_original K R ρ true 0).symm
  · rw [originalRelativeMark, pullback.lift_snd]
    fin_cases i
    · exact (chartMark_ground K R ρ false 0).symm
    · exact (chartMark_ground K R ρ false 1).symm
    · exact (chartMark_ground K R ρ true 0).symm

/-- Every affine original standard marked trinion over an arbitrary
coefficient ring has precisely the identity marked automorphism. -/
theorem originalRelativeMark_automorphism_subsingleton :
    Subsingleton (MarkedFamilyIso (toBase K R ρ) (toBase K R ρ)
      (originalRelativeMark K (basePoint K R ρ)) (originalRelativeMark K (basePoint K R ρ))) := by
  have h (a : MarkedFamilyIso (toBase K R ρ) (toBase K R ρ)
      (originalRelativeMark K (basePoint K R ρ)) (originalRelativeMark K (basePoint K R ρ))) :
      a.iso = Iso.refl _ := by
    have h0 := a.marks 0
    have h1 := a.marks 1
    have h2 := a.marks 2
    rw [originalRelativeMark_charts] at h0 h1 h2
    rw [← chartMark_one K R ρ] at h1
    exact three_chart_marks_rigid K R ρ a.iso a.hom_over h0 h1 h2
  exact ⟨fun a b => MarkedFamilyIso.ext_iso ((h a).trans (h b).symm)⟩

end WP.Geometry.RelativeP1
