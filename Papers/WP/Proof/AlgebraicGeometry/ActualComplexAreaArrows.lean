import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedIntegralSheets
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexChernProjection

/-! The derivative of any marked arrow on real coordinates is injective
and intertwines multiplication by the imaginary unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
namespace Area

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}

def rotate (d : ℕ) : RealModel d →L[ℝ] RealModel d :=
  (complexify d).symm.toContinuousLinearMap.comp
    ((Hermitian.J d).comp (complexify d).toContinuousLinearMap)

theorem rotate_apply (v : RealModel d) :
    rotate d v = (complexify d).symm (Complex.I • complexify d v) := rfl

theorem rotate_twice (v : RealModel d) : rotate d (rotate d v) = -v := by
  rw [rotate_apply, rotate_apply, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    Complex.I_mul_I, neg_one_smul, map_neg, ContinuousLinearEquiv.symm_apply_apply]

variable {R : P.Pairs} (b : Arrow R) {x : RealModel d}

theorem derivative (hx : x ∈ (realDiagram R).overlap b) (v : RealModel d) :
    fderiv ℝ ((realDiagram R).arrow b) x v =
      (complexify d).symm (fderiv ℂ b.branch.change (complexify d x) (complexify d v)) := by
  let e := complexify d
  have H := (b.branch.analytic _ hx).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have D := e.symm.hasFDerivAt.comp x (H.comp x e.hasFDerivAt)
  exact congrArg (fun L : RealModel d →L[ℝ] RealModel d => L v) D.fderiv

theorem derivative_rotate (hx : x ∈ (realDiagram R).overlap b) (v : RealModel d) :
    fderiv ℝ ((realDiagram R).arrow b) x (rotate d v) =
      rotate d (fderiv ℝ ((realDiagram R).arrow b) x v) := by
  rw [derivative b hx, derivative b hx, rotate_apply, rotate_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply, map_smul]

theorem derivative_ne_zero (hx : x ∈ (realDiagram R).overlap b)
    {v : RealModel d} (hv : v ≠ 0) : fderiv ℝ ((realDiagram R).arrow b) x v ≠ 0 := by
  let f := b.branch.change
  let e := complexify d
  have h : e x ∈ f.source := hx
  have hf := (b.branch.analytic _ h).differentiableAt.hasFDerivAt
  have hg := (b.branch.analytic_inv _ (f.map_source h)).differentiableAt.hasFDerivAt
  have he : f.symm ∘ f =ᶠ[𝓝 (e x)] id := by
    filter_upwards [f.open_source.mem_nhds h] with y hy
    exact f.left_inv hy
  have hc : fderiv ℂ f.symm (f (e x)) (fderiv ℂ f (e x) (e v)) = e v := by
    have H := (hg.comp (e x) hf).fderiv.symm.trans (he.fderiv_eq (𝕜 := ℂ))
    rw [fderiv_id] at H
    exact congrArg (fun L : Model d →L[ℂ] Model d => L (e v)) H
  rw [derivative b hx]
  intro h0
  have hz : fderiv ℂ f (e x) (e v) = 0 := e.symm.injective (h0.trans (map_zero e.symm).symm)
  rw [hz, map_zero] at hc
  exact hv (e.injective (hc.symm.trans (map_zero e).symm))

end Area
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
