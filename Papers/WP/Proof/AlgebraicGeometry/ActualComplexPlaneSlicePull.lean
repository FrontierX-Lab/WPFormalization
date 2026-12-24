import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreReadoutOrientation
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneParametrization

/-! The pullback on a real slice agrees with the disk pullback times its signed Jacobian. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


variable {ι : Type} [Fintype ι]


open WP.Geometry.Cohomology WP.External.TopPairing
variable {I A : Type} {d : ℕ} {C : Cover ι}
    {S : OpenSmoothChartArrows I A (RealModel d)}


namespace Parametrization

variable (P : Parametrization C S)



open WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision.FibrePatch

theorem slice_pull (β : S.forms 2) (i : ι) (j : I) (a : A)
    (ha : S.source a = P.index i) (hb : S.target a = j)
    (f : RealModel 1 → RealModel d) (r : RealModel 1 → RealModel 1)
    (w : RealModel 1) (hd : DifferentiableAt ℝ r w)
    (ht : P.param i (axisR (r w)) ∈ S.overlap a)
    (he : S.arrow a ∘ P.param i ∘ axisR ∘ r =ᶠ[𝓝 w] f) :
    β.val j (f w) (fun k => fderiv ℝ f w (Pi.basisFun ℝ (Fin 2) k)) =
      (fderiv ℝ r w).det * P.pull β i (axisR (r w)) ![1, Complex.I] := by
  let z := axisR (r w)
  have h := β.property.2.2 a _ ht
  have h0 : S.arrow a (P.param i z) = f w := he.eq_of_nhds
  rw [ha,hb,h0] at h
  have hs := ((S.smooth a).contDiffAt ((S.overlapOpen a).mem_nhds ht)).differentiableAt (by simp)
  have hp := (P.smooth i).differentiable (by simp) z
  have hi := axisR.hasFDerivAt.comp w hd.hasFDerivAt
  have hf := ((hs.hasFDerivAt.comp w (hp.hasFDerivAt.comp w hi)).congr_of_eventuallyEq he.symm)
  rw [hf.fderiv]
  have H := congrArg (fun T : OpenSmoothChartArrows.ModelForm (RealModel d) 2 =>
    T.compContinuousLinearMap (fderiv ℝ (P.param i) z)) h
  have H' := realTopForm_comp_basis (Pi.basisFun ℝ (Fin 2))
    ((P.pull β i z).compContinuousLinearMap axisR.toContinuousLinearMap) (fderiv ℝ r w)
  change (P.pull β i z) (fun k => axisR (fderiv ℝ r w (Pi.basisFun ℝ (Fin 2) k))) =
    _ * (P.pull β i z) (fun k => axisR (Pi.basisFun ℝ (Fin 2) k)) at H'
  rw [show (fun k => axisR (Pi.basisFun ℝ (Fin 2) k)) =
    ![1, Complex.I] from complexify_basis_one] at H'
  rw [← H']
  unfold pull
  rw [H]
  rfl

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
