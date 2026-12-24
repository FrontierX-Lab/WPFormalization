import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreGreen
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Determinant

/-! The real two-dimensional gradient pairing transforms exactly by the
volume Jacobian under changes of holomorphic disk coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Plane

def dot (f g : ℂ → ℝ) (z : ℂ) :=
  dir 1 f z * dir 1 g z + dir Complex.I f z * dir Complex.I g z

private theorem decompose (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have he : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul, Complex.re_add_im]
  exact (congrArg L he).symm.trans (by rw [map_add, map_smul, map_smul]; rfl)

private theorem rotate (L : ℂ →L[ℂ] ℂ) : L Complex.I = Complex.I * L 1 := by
  simpa using L.map_smul Complex.I (1 : ℂ)

theorem determinant (L : ℂ →L[ℂ] ℂ) :
    |(L.restrictScalars ℝ).det| = Complex.normSq (L 1) := by
  have he : (L.restrictScalars ℝ).det = Complex.normSq (L 1) := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, rotate, Complex.normSq_apply]
  rw [he, abs_of_nonneg (Complex.normSq_nonneg _)]

variable {f g : ℂ → ℝ} {F : ℂ → ℂ} {z : ℂ}

theorem conformal (hF : DifferentiableAt ℂ F z)
    (hf : DifferentiableAt ℝ f (F z)) (hg : DifferentiableAt ℝ g (F z)) :
    dot (f ∘ F) (g ∘ F) z = |(fderiv ℝ F z).det| * dot f g (F z) := by
  let A := fderiv ℝ f (F z)
  let B := fderiv ℝ g (F z)
  let L := fderiv ℂ F z
  unfold dot dir
  rw [fderiv_comp z hf (hF.restrictScalars ℝ), fderiv_comp z hg (hF.restrictScalars ℝ),
    hF.fderiv_restrictScalars ℝ, determinant]
  change A (L 1) * B (L 1) + A (L Complex.I) * B (L Complex.I) =
    Complex.normSq (L 1) * (A 1 * B 1 + A Complex.I * B Complex.I)
  rw [rotate, decompose A (L 1), decompose B (L 1), decompose A (Complex.I * L 1),
    decompose B (Complex.I * L 1)]
  simp [Complex.normSq_apply]
  ring

theorem dot_congr {f' g' : ℂ → ℝ} (hf : f =ᶠ[𝓝 z] f') (hg : g =ᶠ[𝓝 z] g') :
    dot f g z = dot f' g' z := by
  unfold dot dir
  rw [hf.fderiv_eq, hg.fderiv_eq]

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
