import Papers.WP.Proof.Spectral.Classical.PositiveActualGround
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexCollarEnergy

/-! Unique positivity of a nonnegative eigenvector used for nodal limits. -/

noncomputable section

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A nonzero, almost-everywhere nonnegative actual eigenvector cannot
vanish almost everywhere on a nonempty open subset. -/
theorem actual_nonnegative_eigenvector_no_open_zero
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    {lam : ℝ} (hLam : 0 ≤ lam) (v : ActualOperator.H Γ)
    (hv : v ∈ eigenspace (ActualOperator.laplacian Γ hG) lam) (hNe : v ≠ 0)
    (hNonneg : ∀ᵐ p ∂ActualPDE.surfaceArea Γ, (v p).im = 0 ∧ 0 ≤ (v p).re)
    (U : Set (ActualPDE.Surface Γ)) (hU : IsOpen U) (hUNe : U.Nonempty) :
    ¬ (∀ᵐ p ∂ActualPDE.surfaceArea Γ, p ∈ U → v p = 0) := by
  intro hZero
  let μ := ActualPDE.surfaceArea Γ
  have hEigen : v ∈ (eigenspace (ActualOperator.laplacian Γ hG) lam : Set _) := hv
  rw [ActualOperator.eigenspace_carrier_eq_pde Γ hG] at hEigen
  obtain ⟨u,hu,huv⟩ := hEigen
  have hAE := hu.1.2.coeFn_toLp
  rw [huv] at hAE
  have hCont : Continuous u := actual_complex_surface_continuous Γ u (hu.1.1.of_le (by simp))
  let w (p : ActualPDE.Surface Γ) : ℂ := ((max (u p).re 0 : ℝ) : ℂ)
  have hwCont : Continuous w := Complex.continuous_ofReal.comp
    ((Complex.continuous_re.comp hCont).max continuous_const)
  have hPoint : u = w := by
    apply Measure.eq_of_ae_eq (μ := μ) _ hCont hwCont
    filter_upwards [hAE,hNonneg] with p hp hPos
    obtain ⟨hIm,hRe⟩ := hPos
    rw [hp] at hIm hRe
    exact Complex.ext (by simp [w,max_eq_left hRe]) (by simpa [w] using hIm)
  have hReal (p : ActualPDE.Surface Γ) : (u p).im = 0 ∧ 0 ≤ (u p).re := by
    have hp := congrFun hPoint p
    change u p = (max (u p).re 0 : ℝ) at hp
    exact ⟨(congrArg Complex.im hp).trans (Complex.ofReal_im _),
      (le_max_right _ _).trans_eq (by simpa only [Complex.ofReal_re] using (congrArg Complex.re hp).symm)⟩
  have huNe : hu.1.2.toLp u ≠ 0 := huv ▸ hNe
  have hStrict :=
    WP.V5.Spectral.PositiveGround.actual_nonnegative_eigensection_strictly_positive Γ hLam hu hReal huNe
  have hNo : ∀ᵐ p ∂μ, p ∉ U := by
    filter_upwards [hAE,hZero] with p hp hD hIn
    have hZ : u p = 0 := hp.symm.trans (hD hIn)
    have hPos := hStrict p
    rw [hZ,Complex.zero_re] at hPos
    exact (lt_irrefl _ hPos)
  exact hU.measure_ne_zero μ hUNe (by simpa using (ae_iff.mp hNo))

end WP.V5.Spectral.Classical
