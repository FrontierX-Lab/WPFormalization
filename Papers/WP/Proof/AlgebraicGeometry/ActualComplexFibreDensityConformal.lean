import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreDensityHeight

/-! For a holomorphic change of disks the coefficient of the real curvature
of a weight transforms with the same density as plane area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol


namespace FibreIntegral.Relative


open MeasureTheory

namespace Density

theorem area (W : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (L : ℂ →L[ℂ] ℂ) :
    W ![L 1, L Complex.I] = |(L.restrictScalars ℝ).det| * W ![1, Complex.I] := by
  have hd : (L.restrictScalars ℝ).det = Complex.normSq (L 1) := by
    have hi : L Complex.I = Complex.I * L 1 := by simpa using L.map_smul Complex.I (1 : ℂ)
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hi, Complex.normSq_apply]
  let A := (L.restrictScalars ℝ).toLinearMap
  have hv : ![L 1,L Complex.I] = A ∘ Complex.basisOneI := by
    funext i
    fin_cases i <;> simp [A]
  have hb : ![(1 : ℂ),Complex.I] = (Complex.basisOneI : Fin 2 → ℂ) := by
    funext i
    fin_cases i <;> simp
  rw [hv,hb]
  conv_lhs => rw [W.eq_smul_basis_det Complex.basisOneI]
  rw [AlternatingMap.smul_apply,Module.Basis.det_comp,Module.Basis.det_self,mul_one,
    smul_eq_mul,mul_comm,abs_of_nonneg (hd.symm ▸ Complex.normSq_nonneg _)]

theorem coefficient {F : OpenPartialHomeomorph ℂ ℂ}
    (hF : ∀ z ∈ F.source, DifferentiableAt ℂ F z)
    {z : ℂ} (hz : z ∈ F.source) {f g : ℂ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (he : f =ᶠ[𝓝 z] g ∘ F) :
    hessian Radial.J f 1 Complex.I z =
      |(fderiv ℝ F z).det| * hessian Radial.J g 1 Complex.I (F z) := by
  have hd : DifferentiableOn ℂ F F.source := fun x hx => (hF x hx).differentiableWithinAt
  have hs : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ F y := by
    filter_upwards [F.open_source.mem_nhds hz] with y hy
    exact ((hd.contDiffOn (n := ∞) F.open_source).contDiffAt
      (F.open_source.mem_nhds hy)).restrict_scalars ℝ
  have hc : ∀ᶠ y in 𝓝 z, ∀ v, fderiv ℝ F y (Radial.J v) = Radial.J (fderiv ℝ F y v) := by
    filter_upwards [F.open_source.mem_nhds hz] with y hy v
    rw [(hF y hy).fderiv_restrictScalars ℝ]
    exact (fderiv ℂ F y).map_smul Complex.I v
  rw [pull he hf hg hs hc, (hF z hz).fderiv_restrictScalars ℝ, ← read_hessian Radial.J hg]
  exact area ((extDeriv (dc Radial.J g) (F z)).toAlternatingMap) (fderiv ℂ F z)

end Density

end FibreIntegral.Relative

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
