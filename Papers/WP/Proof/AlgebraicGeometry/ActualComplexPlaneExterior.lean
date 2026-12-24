import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibrePartitionGreen
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionStokes

/-! Stokes on a complex curve using a finite smooth partition of unity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


def exterior (f : ℂ → ℝ) (a : ℂ → ℂ →L[ℝ] ℝ) (z : ℂ) :=
  dir 1 f z * a z Complex.I - dir Complex.I f z * a z 1

private theorem coordinates (L : ℂ →L[ℝ] ℝ) (z : ℂ) :
    L z = z.re * L 1 + z.im * L Complex.I := by
  have he : z.re • (1 : ℂ) + z.im • Complex.I = z := by
    simp [Complex.real_smul, Complex.re_add_im]
  exact (congrArg L he).symm.trans (by rw [map_add,map_smul,map_smul]; rfl)

theorem exterior_change {F : ℂ → ℂ} {z : ℂ} {f g : ℂ → ℝ} {a b : ℂ → ℂ →L[ℝ] ℝ}
    (hF : DifferentiableAt ℂ F z) (hg : DifferentiableAt ℝ g (F z))
    (hf : f =ᶠ[𝓝 z] g ∘ F) (ha : a z = (b (F z)).comp (fderiv ℝ F z)) :
    exterior f a z = |(fderiv ℝ F z).det| * exterior g b (F z) := by
  let A := fderiv ℝ g (F z)
  let B := b (F z)
  let L := fderiv ℂ F z
  have ht : L Complex.I = Complex.I * L 1 := by simpa using L.map_smul Complex.I (1 : ℂ)
  unfold exterior dir
  rw [hf.fderiv_eq,ha,fderiv_comp z hg (hF.restrictScalars ℝ),hF.fderiv_restrictScalars ℝ,
    determinant]
  change A (L 1) * B (L Complex.I) - A (L Complex.I) * B (L 1) =
    Complex.normSq (L 1) * (A 1 * B Complex.I - A Complex.I * B 1)
  rw [ht,coordinates A (L 1),coordinates B (L 1),coordinates A (Complex.I * L 1),
    coordinates B (Complex.I * L 1)]
  simp [Complex.normSq_apply]
  ring

theorem exterior_zero {z : ℂ} {f : ℂ → ℝ} (h : z ∉ tsupport f) (a : ℂ → ℂ →L[ℝ] ℝ) :
    exterior f a z = 0 := by
  simp only [exterior,dir,(notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq]
  simp

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
