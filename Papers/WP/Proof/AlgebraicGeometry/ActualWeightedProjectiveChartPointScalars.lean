import Papers.WP.Proof.AlgebraicGeometry.ActualProjEvaluatedChart
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveVectorChart
import Papers.WP.Proof.AlgebraicGeometry.ActualWeightedProjectiveScalarChange

/-! The actual weighted-coordinate chart points commute with literal coefficient maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R S T ι : Type} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] (d : ℕ)

private abbrev W (K : Type) [CommRing K] := weightedHomogeneousSubmodule K (fun _ : ι => d)
local instance weightedProjectiveChartPointScalarGrading (K : Type) [CommRing K] :
    GradedAlgebra (W (ι := ι) d K) :=
  weightedGradedAlgebra _ _

private abbrev c := actualWeightedProjectiveGradedCoefficients R S (fun _ : ι => d)

private theorem coefficient_eval (v : ι → T) :
    (aeval (R := S) v).toRingHom.comp (c (R := R) (S := S) (ι := ι) d).toRingHom =
      (aeval (R := R) v).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change aeval (R := S) v (MvPolynomial.map (algebraMap R S) (C a)) =
      aeval (R := R) v (C a)
    rw [MvPolynomial.map_C, aeval_C, aeval_C]
    exact (IsScalarTower.algebraMap_apply R S T a).symm
  · intro i
    change aeval (R := S) v (MvPolynomial.map (algebraMap R S) (X i)) =
      aeval (R := R) v (X i)
    rw [MvPolynomial.map_X, aeval_X, aeval_X]

set_option maxHeartbeats 850000 in
-- The coordinate denominator is the same variable under the actual graded coefficient map.
/-- An actual chart point over the changed coefficients maps to the actual
point with the same coordinate values over the original coefficients. -/
theorem actualWeightedProjectiveChartPoint_scalar (v : ι → T) (i : ι)
    (hi : IsUnit (v i)) (hd : 0 < d) :
    actualWeightedProjectiveChartPoint (R := S) d v
        (show IsUnit (aeval v (X i)) by rwa [aeval_X])
        (isWeightedHomogeneous_X S (fun _ : ι => d) i) hd ≫
      actualWeightedProjectiveScalarMap R S (fun _ : ι => d) =
    actualWeightedProjectiveChartPoint (R := R) d v
      (show IsUnit (aeval v (X i)) by rwa [aeval_X])
      (isWeightedHomogeneous_X R (fun _ : ι => d) i) hd := by
  let f := c (R := R) (S := S) (ι := ι) d
  let e := (aeval (R := S) v).toRingHom
  let hs : (X i : MvPolynomial ι R) ∈ W d R d := isWeightedHomogeneous_X R (fun _ : ι => d) i
  have hX : f (X i) = X i := MvPolynomial.map_X _ _
  have hu : IsUnit (e (f (X i))) := by
    rw [hX]
    change IsUnit (aeval v (X i))
    rwa [aeval_X]
  obtain ⟨hf, he⟩ := actualWeightedProjectiveScalarMap_eq_ProjMap R S (fun _ : ι => d)
  have h₀ := actualProjEvaluatedChartPoint_comp_readout e f _ (actualProjChartReadout_map f hf)
    hu hs hd
  have hr {a b : MvPolynomial ι S} (h : a = b)
      (ha : a ∈ W d S d) (hb : b ∈ W d S d) (hu : IsUnit (e a)) (hv : IsUnit (e b)) :
      actualProjEvaluatedChartPoint e hu ha hd = actualProjEvaluatedChartPoint e hv hb hd := by
    subst b
    rfl
  have hAlg {a b : MvPolynomial ι R →+* T} (h : a = b)
      (hu : IsUnit (a (X i))) (hv : IsUnit (b (X i))) :
      actualProjEvaluatedChartPoint a hu hs hd = actualProjEvaluatedChartPoint b hv hs hd := by
    subst b
    rfl
  rw [he]
  exact (congrArg (· ≫ Proj.map f hf) (hr hX (f.map_mem hs) _ hu _).symm).trans
    (h₀.trans (hAlg (coefficient_eval d v) _ _))

end WP.AlgebraicGeometry.MarkedCurves
