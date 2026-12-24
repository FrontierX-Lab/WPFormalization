import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeLineInfinityIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualLineFrameFunctionalCoefficients
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentDegreeOne

/-! Actual fibrewise coefficients of the positive infinity line are
the original degree-one polynomial pair on the actual projective charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial LaurentPolynomial
open WP.Geometry.RelativeP1 WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf.UnitPullback
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] (ρ : Polynomial K →+* R)

private abbrev σ := chartMark K R ρ true 0
private abbrev A := Spec (CommRingCat.of (Polynomial R))
private abbrev W := Spec (CommRingCat.of (LaurentPolynomial R))
private abbrev P := Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))
private abbrev Q := Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial R))

/-- The local polynomial coefficient of an actual section of the
dual of the infinity ideal on one of the original charts. -/
def infinityIdealFunctional_polynomial (b : Bool)
    (a : unit (A R) ≅ (Scheme.Modules.pullback (polynomialChart K R ρ b)).obj
      (ideal (σ K R ρ))) (g : ideal (σ K R ρ) ⟶ unit (Line K R ρ)) : Polynomial R :=
  (P R).hom (unitCoefficient (a.hom ≫ pullUnitFunctional (polynomialChart K R ρ b) g))

private theorem overlap_appTop_polynomial (b : Bool) (p : Γ(A R, ⊤)) :
    (Q R).hom ((overlapMorphism R b).appTop p) = overlapRingMap R b ((P R).hom p) := by
  exact ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (overlapRingMap R b))) p

set_option maxHeartbeats 900000 in
-- The comparison uses the original Laurent intersection and both independent module pullbacks.
/-- The two actual polynomial reads of any global infinity-ideal
functional satisfy the positive degree-one Laurent matching equation. -/
theorem infinityIdealFunctional_laurent_matching
    (a : ∀ b, unit (A R) ≅ (Scheme.Modules.pullback (polynomialChart K R ρ b)).obj
      (ideal (σ K R ρ)))
    (h0 : infinityIdealFunctional_polynomial K R ρ false (a false) (inclusion (σ K R ρ)) = 1)
    (h1 : infinityIdealFunctional_polynomial K R ρ true (a true) (inclusion (σ K R ρ)) = X)
    (g : ideal (σ K R ρ) ⟶ unit (Line K R ρ)) :
    (infinityIdealFunctional_polynomial K R ρ true (a true) g).toLaurent =
      T 1 * LaurentPolynomial.invert
        (infinityIdealFunctional_polynomial K R ρ false (a false) g).toLaurent := by
  let j (b : Bool) := polynomialChart K R ρ b
  let v := overlapMorphism R
  let w := v false ≫ j false
  have h (b : Bool) : v b ≫ j b = w := by
    cases b
    · rfl
    · exact (overlap_square K R ρ).symm
  let a₀ := transportedUnitFrame (j false) (v false) w (h false) (a false)
  let a₁ := transportedUnitFrame (j true) (v true) w (h true) (a true)
  have hh := lineFunctional_coefficients_cross a₀ a₁
    (pullUnitFunctional w g) (pullUnitFunctional w (inclusion (σ K R ρ)))
  dsimp only [a₀,a₁] at hh
  simp only [transportedUnitFrame_coefficient] at hh
  have he := congrArg (fun x : Γ(W R, ⊤) => (Q R).hom x) hh
  rw [map_mul,map_mul,overlap_appTop_polynomial,overlap_appTop_polynomial,
    overlap_appTop_polynomial,overlap_appTop_polynomial] at he
  change overlapRingMap R false (infinityIdealFunctional_polynomial K R ρ false (a false) g) *
      overlapRingMap R true (infinityIdealFunctional_polynomial K R ρ true (a true)
        (inclusion (σ K R ρ))) =
    overlapRingMap R false (infinityIdealFunctional_polynomial K R ρ false (a false)
      (inclusion (σ K R ρ))) *
        overlapRingMap R true (infinityIdealFunctional_polynomial K R ρ true (a true) g) at he
  rw [h0,h1,map_one,one_mul,overlapRingMap_X,negative_overlap,RingHom.comp_apply,
    positive_overlap] at he
  exact he.symm.trans (mul_comm _ _)

/-- The genuine infinity ideal has compatible charts with inclusion
coefficients one and the inverse coordinate. Hence each global section
of its positive dual has a unique pair of degree-one coefficients. -/
theorem exists_originalInfinityFunctional_degreeOne_coordinates :
    ∃ (a : ∀ b, unit (A R) ≅ (Scheme.Modules.pullback (polynomialChart K R ρ b)).obj
        (ideal (σ K R ρ))),
      infinityIdealFunctional_polynomial K R ρ false (a false) (inclusion (σ K R ρ)) = 1 ∧
      infinityIdealFunctional_polynomial K R ρ true (a true) (inclusion (σ K R ρ)) = X ∧
      ∀ g : ideal (σ K R ρ) ⟶ unit (Line K R ρ), ∃! c : R × R,
        infinityIdealFunctional_polynomial K R ρ false (a false) g =
          Polynomial.C c.1 + Polynomial.C c.2 * X ∧
        infinityIdealFunctional_polynomial K R ρ true (a true) g =
          Polynomial.C c.2 + Polynomial.C c.1 * X := by
  have hi := actualRelativeInfinity_finiteChart_isIso K R ρ
  let B := asIso ((Scheme.Modules.pullback (polynomialChart K R ρ false)).map
    (inclusion (σ K R ρ))) ≪≫ unitPullbackIso (polynomialChart K R ρ false)
  obtain ⟨b,hb⟩ := actualRelativeInfinity_inverseChart_frame K R ρ
  let a (i : Bool) : unit (A R) ≅ (Scheme.Modules.pullback (polynomialChart K R ρ i)).obj
      (ideal (σ K R ρ)) :=
    match i with
    | false => B.symm
    | true => b
  have hf : infinityIdealFunctional_polynomial K R ρ false (a false) (inclusion (σ K R ρ)) = 1 := by
    change (P R).hom (unitCoefficient (B.inv ≫ B.hom)) = _
    rw [Iso.inv_hom_id]
    exact map_one (P R).hom.hom
  have ht : infinityIdealFunctional_polynomial K R ρ true (a true) (inclusion (σ K R ρ)) = X := by
    unfold infinityIdealFunctional_polynomial pullUnitFunctional
    rw [hb]
    exact Iso.inv_hom_id_apply _ _
  refine ⟨a,hf,ht,fun g => ?_⟩
  exact WP.AlgebraicGeometry.ProjectiveH1.laurentDegreeOneMatching _ _
    (infinityIdealFunctional_laurent_matching K R ρ a hf ht g)

end WP.AlgebraicGeometry.MarkedCurves
