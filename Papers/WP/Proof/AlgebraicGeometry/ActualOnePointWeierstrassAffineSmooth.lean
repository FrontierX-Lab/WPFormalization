import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassChartSmooth
import Papers.WP.Proof.Geometry.GeometricNodalCurveFamilies

/-! Actual smooth affine points of the original Weierstrass projective cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MvPolynomial
open WP.Geometry.Prestable
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable (K : Type) [Field K] (A B : K) (j i : Fin 3) (hij : i ≠ j)

private abbrev S := normalizedChartRing K A B j
private abbrev J := (normalizedChartPresentation K A B j i hij).jacobian
private abbrev T := normalizedChartSmoothRing K A B j i hij

/-- A point in the original affine chart with nonzero selected Jacobian
in its residue field lies in the actual relative-one smooth locus. -/
theorem chart_smoothAt_of_jacobian_notMem (p : Spec (CommRingCat.of (S K A B j)))
    (h : J K A B j i hij ∉ p.asIdeal) :
    SmoothAt (toBase K A B)
      ((Spec.map (CommRingCat.ofHom (normalizedChartEquiv K A B j).toRingHom) ≫
        intoCurve K A B j) p) := by
  let L := Spec.map (CommRingCat.ofHom (algebraMap (S K A B j) (T K A B j i hij)))
  have hRange : Set.range (PrimeSpectrum.comap (algebraMap (S K A B j) (T K A B j i hij))) =
      (PrimeSpectrum.basicOpen (J K A B j i hij) : Set (PrimeSpectrum (S K A B j))) :=
    PrimeSpectrum.localization_away_comap_range (T K A B j i hij) (J K A B j i hij)
  have hp : (p : PrimeSpectrum (S K A B j)) ∈
      Set.range (PrimeSpectrum.comap (algebraMap (S K A B j) (T K A B j i hij))) := by
    rw [hRange]
    exact (PrimeSpectrum.mem_basicOpen _ p).mpr h
  obtain ⟨q, hq⟩ := hp
  change L q = p at hq
  let f := normalizedChartSmoothIntoCurve K A B j i hij
  refine ⟨Spec (CommRingCat.of (T K A B j i hij)), f,
    normalizedChartSmoothIntoCurve_isOpenImmersion K A B j i hij, q, ?_,
    normalizedChartSmoothIntoCurve_relativeDimensionOne K A B j i hij⟩
  change (Spec.map (CommRingCat.ofHom (normalizedChartEquiv K A B j).toRingHom) ≫
    intoCurve K A B j) (L q) = _
  rw [hq]

private abbrev affineX := normalizedChartVariable K A B 2 0
private abbrev affineY := normalizedChartVariable K A B 2 1

/-- The original `Z = 1` chart Jacobian in the `Y` coordinate is `2Y`. -/
theorem affine_jacobian_y : (normalizedChartPresentation K A B 2 1 (by decide)).jacobian =
    2 * affineY K A B := by
  rw [normalizedChartPresentation_jacobian]
  change Ideal.Quotient.mk (normalizedChartIdeal K A B 2) (pderiv (1 : Fin 3) (equation K A B)) = _
  rw [← normalizedChart_eval K A B 2]
  simp [equation, affineY]

/-- The original `Z = 1` chart Jacobian in the `X` coordinate is `-(3X² + A)`. -/
theorem affine_jacobian_x : (normalizedChartPresentation K A B 2 0 (by decide)).jacobian =
    -(3 * affineX K A B ^ 2 + algebraMap K (normalizedChartRing K A B 2) A) := by
  rw [normalizedChartPresentation_jacobian]
  change Ideal.Quotient.mk (normalizedChartIdeal K A B 2) (pderiv (0 : Fin 3) (equation K A B)) = _
  rw [← normalizedChart_eval K A B 2]
  simp [equation, affineX, sub_eq_add_neg, add_comm]

/-- Off the affine Jacobian zero set the original short projective cubic is smooth. -/
theorem affine_smoothAt_of_partial_notMem (p : Spec (CommRingCat.of (normalizedChartRing K A B 2)))
    (h : 2 * affineY K A B ∉ p.asIdeal ∨
      -(3 * affineX K A B ^ 2 + algebraMap K (normalizedChartRing K A B 2) A) ∉ p.asIdeal) :
    SmoothAt (toBase K A B)
      ((Spec.map (CommRingCat.ofHom (normalizedChartEquiv K A B 2).toRingHom) ≫
        intoCurve K A B 2) p) := by
  rcases h with hy | hx
  · exact chart_smoothAt_of_jacobian_notMem K A B 2 1 (by decide) p
      ((affine_jacobian_y K A B).symm ▸ hy)
  · exact chart_smoothAt_of_jacobian_notMem K A B 2 0 (by decide) p
      ((affine_jacobian_x K A B).symm ▸ hx)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
