import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMoments

/-! A single oriented tensor detects the relative degree. This includes a zero-dimensional
base, where its determinant is the empty product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {W : Type} [MeasurableSpace W] {ρ : Measure W}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}

namespace FibreCharts

variable (D : FibreCharts F U V ρ) {p q : ℕ}

theorem density_smul (h : p + q = 2 * e) (β : (realDiagram S).forms p)
    (i : Fin M) (j : Fin N) (z : RealModel d × W)
    (A : OpenSmoothChartArrows.ModelForm (RealModel d) q) (a : ℝ) :
    D.density h β i j z (a • A) = a * D.density h β i j z A := by
  have he : (a • A).compContinuousLinearMap (D.tangent i j z) =
      a • A.compContinuousLinearMap (D.tangent i j z) := by
    ext
    rfl
  unfold density
  rw [he, map_smul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem moment_smul (h : p + q = 2 * e) (β : (realDiagram S).forms p)
    (j : Fin N) (x : RealModel d) (A : OpenSmoothChartArrows.ModelForm (RealModel d) q)
    (a : ℝ) :
    D.moment h β j x (a • A) = a * D.moment h β j x A := by
  simp only [moment, density_smul, integral_const_mul, Finset.mul_sum]


def orientation (d : ℕ) : OpenSmoothChartArrows.ModelForm (RealModel d) (2 * d) := by
  let b := Pi.basisFun ℝ (Fin (2 * d))
  refine ⟨⟨b.det.toMultilinearMap, ?_⟩, fun v _ _ h hij => b.det.map_eq_zero_of_eq v h hij⟩
  change Continuous (fun v => (Pi.basisFun ℝ (Fin (2 * d))).det v)
  simp_rw [Pi.basisFun_det_apply]
  exact (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det

theorem top_tensor (A : OpenSmoothChartArrows.ModelForm (RealModel d) (2 * d)) :
    A = A (Pi.basisFun ℝ (Fin (2 * d))) • orientation d := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  exact A.toAlternatingMap.eq_smul_basis_det (Pi.basisFun ℝ (Fin (2 * d)))

theorem moment_top (h : p + 2 * d = 2 * e) (β : (realDiagram S).forms p)
    (j : Fin N) (x : RealModel d) (A : OpenSmoothChartArrows.ModelForm (RealModel d) (2 * d)) :
    D.moment h β j x A =
      A (Pi.basisFun ℝ (Fin (2 * d))) * D.moment h β j x (orientation d) := by
  conv_lhs => rw [top_tensor A]
  exact D.moment_smul _ _ _ _ _ _

end FibreCharts

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
