import Mathlib.Tactic.FinCases
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointOriginalShortProjectiveMorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartPresentation
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeGenusOneCubicCoordinateRing

/-! The normalized short algebra readout identifies the original affine chart. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type} [CommRing R] (A B : R)

set_option backward.isDefEq.respectTransparency false in
private theorem zChartEquiv_coordinate_readout (i : Fin 3) :
    zChartEquiv R A B (chartCoordinate R A B 2 i) =
      (![AdjoinRoot.of (zChartPolynomial A B) Polynomial.X, AdjoinRoot.root (zChartPolynomial A B),
        1] : Fin 3 → zChartAlgebra A B) i := by
  let w : Fin 3 → zChartAlgebra A B :=
    ![AdjoinRoot.of (zChartPolynomial A B) Polynomial.X, AdjoinRoot.root (zChartPolynomial A B), 1]
  have h0 : w 0 = AdjoinRoot.of (zChartPolynomial A B) Polynomial.X := rfl
  have h1 : w 1 = AdjoinRoot.root (zChartPolynomial A B) := rfl
  have h2 : w 2 = 1 := rfl
  have hEval : MvPolynomial.eval₂Hom (algebraMap R (zChartAlgebra A B)) w (equation R A B) = 0 := by
    have h := zChartPolynomial_relation A B
    rw [equation]
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      h0, h1, h2, one_pow, mul_one]
    simp only [map_add, map_mul, map_pow] at h
    change _ = AdjoinRoot.of (zChartPolynomial A B) Polynomial.X ^ 3 +
      algebraMap R (zChartAlgebra A B) A * AdjoinRoot.of (zChartPolynomial A B) Polynomial.X +
      algebraMap R (zChartAlgebra A B) B at h
    linear_combination h
  exact chartDehomogenize_coordinate R A B 2 (algebraMap R _) w h2 hEval i

set_option maxHeartbeats 1000000 in
-- The two polynomial evaluations are compared on all three actual chart coordinates.
/-- The actual `Z`-chart ring map, with the displayed coordinate and ground values, is
the original normalized short coordinate algebra equivalence. -/
theorem actualShortAffineReadout_ringHom_eq {T : Type} [CommRing T] [Algebra R T]
    (x y : T) (f : chartRing R A B 2 →+* T) (e : zChartAlgebra A B ≃ₐ[R] T)
    (hGround : ∀ r, f (chartGround R A B 2 r) = algebraMap R T r)
    (hCoordinates : ∀ i, f (chartCoordinate R A B 2 i) = (![x, y, 1] : Fin 3 → T) i)
    (hRead : ∀ p : Polynomial (Polynomial R), e (AdjoinRoot.mk (zChartPolynomial A B) p) =
      RelativeGenusOne.actualGenusOneCubicEvaluation x y p) :
    f = ((zChartEquiv R A B).trans e.toRingEquiv).toRingHom := by
  let g := ((zChartEquiv R A B).trans e.toRingEquiv).toRingHom
  have hx : e (AdjoinRoot.of (zChartPolynomial A B) Polynomial.X) = x := by
    change e (AdjoinRoot.mk (zChartPolynomial A B) (Polynomial.C Polynomial.X)) = x
    rw [hRead, RelativeGenusOne.actualGenusOneCubicEvaluation_first, Polynomial.aeval_X]
  have hy : e (AdjoinRoot.root (zChartPolynomial A B)) = y := by
    change e (AdjoinRoot.mk (zChartPolynomial A B) Polynomial.X) = y
    rw [hRead, RelativeGenusOne.actualGenusOneCubicEvaluation_second]
  have h : f.comp (chartEval R A B 2) = g.comp (chartEval R A B 2) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, chartEval_C, hGround]
      change algebraMap R T r = e (zChartEquiv R A B (chartGround R A B 2 r))
      rw [zChartEquiv_ground, e.commutes]
    · intro i
      simp only [RingHom.comp_apply, chartEval_X, hCoordinates]
      change (![x, y, 1] : Fin 3 → T) i = e (zChartEquiv R A B (chartCoordinate R A B 2 i))
      rw [zChartEquiv_coordinate_readout]
      fin_cases i <;> simp [hx, hy]
  apply RingHom.ext
  intro z
  obtain ⟨p, rfl⟩ := chartEval_surjective R A B 2 z
  exact DFunLike.congr_fun h p

/-- An original affine open with the actual short algebra readout is the literal `Z`-chart
as a scheme over the original projective curve. -/
theorem exists_actualOriginalShortAffineChartIso {X : Scheme.{0}} (V : X.Opens)
    [Algebra R Γ(X, V)] (hAffine : IsAffineOpen V)
    (x y : Γ(X, V)) (f : chartRing R A B 2 →+* Γ(X, V)) (e : zChartAlgebra A B ≃ₐ[R] Γ(X, V))
    (hGround : ∀ r, f (chartGround R A B 2 r) = algebraMap R Γ(X, V) r)
    (hCoordinates : ∀ i, f (chartCoordinate R A B 2 i) = (![x, y, 1] : Fin 3 → Γ(X, V)) i)
    (hRead : ∀ p : Polynomial (Polynomial R), e (AdjoinRoot.mk (zChartPolynomial A B) p) =
      RelativeGenusOne.actualGenusOneCubicEvaluation x y p) :
    ∃ E : V.toScheme ≅ (chartOpen R A B 2).toScheme,
      E.hom ≫ (chartOpen R A B 2).ι = fromOriginalOpenSections V f ≫ intoCurve R A B 2 := by
  let eRing := (zChartEquiv R A B).trans e.toRingEquiv
  have hf : f = eRing.toRingHom :=
    actualShortAffineReadout_ringHom_eq A B x y f e hGround hCoordinates hRead
  let : IsIso (CommRingCat.ofHom f) := hf.symm ▸ eRing.toCommRingCatIso.isIso_hom
  let : IsAffine V.toScheme := hAffine
  let : IsIso (fromOriginalOpenSections V f) := by
    unfold fromOriginalOpenSections
    infer_instance
  let E := Proj.basicOpenIsoSpec (grading R A B) (variableClass R A B 2)
    (variableClass_degree_one R A B 2) Nat.zero_lt_one
  refine ⟨asIso (fromOriginalOpenSections V f) ≪≫ E.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, E, Proj.basicOpenIsoSpec_inv_ι]
  rfl

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
