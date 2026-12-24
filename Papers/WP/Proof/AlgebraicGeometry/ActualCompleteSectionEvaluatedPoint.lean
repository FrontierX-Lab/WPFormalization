import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedPolynomialSectionMap
import Papers.WP.Proof.AlgebraicGeometry.ActualProjEvaluatedChart
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveVectorChart

/-! The original complete-section embedding reads the actual evaluated point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K A L ι : Type} [CommRing K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L]
    (G : ℕ → Submodule K A) [GradedAlgebra G] (d : ℕ) (b : Module.Basis ι K (G d))
    (e : A →ₐ[K] L)

private abbrev W := weightedHomogeneousSubmodule K (fun _ : ι => d)
local notation "P" => W (K := K) (ι := ι) d
local instance completeSectionEvaluatedPointGrading : GradedAlgebra P := weightedGradedAlgebra _ _

private abbrev f : P →+*ᵍ G :=
  actualWeightedPolynomialSectionMap G (fun _ => d) (fun j => (b j).val) (fun j => (b j).property)

/-- The actual frame coefficient of each basis section gives its projective coordinate. -/
abbrev actualCompleteSectionEvaluatedCoordinates (j : ι) : L := e (b j).val

private abbrev v := actualCompleteSectionEvaluatedCoordinates G d b e

private theorem polynomial_eval :
    e.toRingHom.comp (f G d b).toRingHom = (aeval (v G d b e)).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    change e (aeval (fun j => (b j).val) (C c)) = aeval (v G d b e) (C c)
    rw [aeval_C, aeval_C, e.commutes]
  · intro k
    change e (aeval (fun j => (b j).val) (X k)) = aeval (v G d b e) (X k)
    rw [aeval_X, aeval_X]

private theorem coordinate_value (k : ι) : e ((f G d b) (X k)) = v G d b e k := by
  change e (aeval (fun j => (b j).val) (X k)) = _
  rw [aeval_X]

private theorem coordinate_unit (k : ι) (hk : IsUnit (v G d b e k)) :
    IsUnit (e ((f G d b) (X k))) :=
  (coordinate_value G d b e k).symm ▸ hk

/-- Evaluation in a nonvanishing original basis coordinate gives a scheme point
of the original section Proj, using the same degree and the same section ring. -/
def actualCompleteSectionEvaluatedPoint (k : ι) (hk : IsUnit (v G d b e k)) (hd : 0 < d) :
    Spec (CommRingCat.of L) ⟶ Proj G :=
  actualProjEvaluatedChartPoint (H := G) e.toRingHom (coordinate_unit G d b e k hk)
    ((f G d b).map_mem (isWeightedHomogeneous_X K (fun _ : ι => d) k)) hd

/-- The genuine evaluated point is over the literal affine ground. -/
theorem actualCompleteSectionEvaluatedPoint_over (k : ι) (hk : IsUnit (v G d b e k))
    (hd : 0 < d) :
    actualCompleteSectionEvaluatedPoint G d b e k hk hd ≫ gradedProjToCoefficients G =
      Spec.algebraMap K L :=
  actualProjEvaluatedChartPoint_over (H := G) e _ _ hd

/-- The original embedding sends the actual evaluated point to the true
weighted-chart point with the original evaluated basis coordinates. -/
theorem actualCompleteSectionEvaluatedPoint_comp (k : ι) (hk : IsUnit (v G d b e k))
    (hd : 0 < d) (i : Proj G ⟶ Proj P)
    (hi : ActualProjChartReadout (f G d b) i) :
    actualCompleteSectionEvaluatedPoint G d b e k hk hd ≫ i =
      actualWeightedProjectiveChartPoint d (v G d b e)
        (show IsUnit (aeval (v G d b e) (X k)) by rwa [aeval_X])
        (isWeightedHomogeneous_X K (fun _ : ι => d) k) hd := by
  rw [actualCompleteSectionEvaluatedPoint,
    actualProjEvaluatedChartPoint_comp_readout (G := P) (H := G) e.toRingHom (f G d b) i hi
      (coordinate_unit G d b e k hk) (isWeightedHomogeneous_X K (fun _ : ι => d) k) hd]
  have he := polynomial_eval G d b e
  let φ := e.toRingHom.comp (f G d b).toRingHom
  have hc : φ = (aeval (v G d b e)).toRingHom := he
  have transfer {t t' : MvPolynomial ι K →+* L}
      (h : t = t') (hu : IsUnit (t (X k))) (hu' : IsUnit (t' (X k))) :
      actualProjEvaluatedChartPoint (H := P) t hu
        (isWeightedHomogeneous_X K (fun _ : ι => d) k) hd =
      actualProjEvaluatedChartPoint (H := P) t' hu'
        (isWeightedHomogeneous_X K (fun _ : ι => d) k) hd := by
    subst t'
    rfl
  exact transfer hc _ _

end WP.AlgebraicGeometry.MarkedCurves
