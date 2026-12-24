import Papers.WP.Proof.Spectral.ActualCuspSpectrumExclusion
import Papers.WP.Proof.Spectral.OperatorFormCore.BottomEigenvalue
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! A compact control term in the energy of the actual quotient Laplacian
suffices for bottom eigenvalue existence below its essential threshold. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open PartialSpectral WP.V5.Spectral.OperatorFormCore WP.Geometry.HyperbolicModel

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_quotient_L2_nontrivial : Nontrivial (H Γ) := by
  let x := OrbitSurface.projection Γ UpperHalfPlane.I
  let B := Metric.ball x 1
  let μ := ActualPDE.surfaceArea Γ
  have hPos : 0 < μ B :=
    Metric.isOpen_ball.measure_pos _ ⟨x, Metric.mem_ball_self zero_lt_one⟩
  have hFin : μ B ≠ ⊤ := measure_ball_lt_top.ne
  let f : H Γ := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hFin (1 : ℂ)
  have hNorm := norm_indicatorConstLp (μ := μ) (p := 2) (hs := Metric.isOpen_ball.measurableSet)
    (hμs := hFin) (c := (1 : ℂ)) (by norm_num) (by norm_num)
  have hReal : 0 < μ.real B := ENNReal.toReal_pos hPos.ne' hFin
  have hf : 0 < ‖f‖ := by
    change 0 < ‖indicatorConstLp 2 Metric.isOpen_ball.measurableSet hFin (1 : ℂ)‖
    rw [hNorm]
    exact mul_pos (by simp) (Real.rpow_pos_of_pos hReal _)
  exact nontrivial_of_ne f 0 (norm_ne_zero_iff.mp hf.ne')

/-- A compact energy defect on the actual closed graph forces the bottom below
`q` to be an eigenvalue of the original Laplacian. -/
theorem actual_bottom_isEigenvalue_of_compact_defect
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) {q C : ℝ}
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K)
    (hEnergy : ∀ p ∈ closedDifferentialGraph Γ,
      q * ‖p.1‖ ^ 2 ≤ (inner ℂ p.1 p.2).re + C * ‖quotientL2Restrict Γ K p.1‖ ^ 2)
    (hBottom : sInf (realSpectrum (laplacian Γ hG)) < q) :
    IsEigenvalue (laplacian Γ hG) (sInf (realSpectrum (laplacian Γ hG))) := by
  let : Nontrivial (H Γ) := actual_quotient_L2_nontrivial Γ
  let A := laplacian Γ hG
  have hSelf := laplacian_selfAdjoint Γ hG
  have hClosed := laplacian_isClosed Γ hG
  have hGraph : A.graph = closedDifferentialGraph Γ := laplacian_graph Γ hG
  have hEssential : essentialRealSpectrum A ⊆ Ici q := by
    refine essentialRealSpectrum_subset_of_compact_defect A hSelf hClosed
      (quotientL2Restrict Γ K) q C ?_ ?_
    · intro p hp
      rw [hGraph] at hp
      exact hEnergy p hp
    · intro M hM
      rw [hGraph]
      exact totallyBounded_quotient_restricted_closedGraph Γ K hK M hM
  exact nonnegative_bottom_isEigenvalue_of_essential_subset A hSelf hClosed
    (laplacian_nonnegative Γ hG) hEssential hBottom

/-- The subquarter bottom is an actual eigenvalue on a finite-area quotient. -/
theorem actual_finiteArea_bottom_isEigenvalue_below_quarter
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hBottom : sInf (realSpectrum (laplacian Γ hG)) < 1 / 4) :
    IsEigenvalue (laplacian Γ hG) (sInf (realSpectrum (laplacian Γ hG))) := by
  obtain ⟨K, hK, hEnergy⟩ := exists_actual_quotient_quarter_compact_defect Γ
  exact actual_bottom_isEigenvalue_of_compact_defect Γ hG K hK hEnergy hBottom

end WP.V5.Task2.CriticalMoving.ActualOperator
