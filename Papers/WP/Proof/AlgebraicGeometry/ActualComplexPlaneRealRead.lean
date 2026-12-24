import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneSlicePull
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneAtlasStokes

/-! Disk integration in the real coordinates used for the slice change of variables. -/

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

def realRead (β : S.forms 2) (i : ι) (w : RealModel 1) :=
  C.weight i i (axisR w) * P.pull β i (axisR w) ![1, Complex.I]

theorem integrable_realRead (β : S.forms 2) (i : ι) :
    Integrable (P.realRead β i) := by
  exact (Complex.volume_preserving_equiv_pi.symm _).integrable_comp_of_integrable
    (P.integrable β i)

theorem integral_realRead (β : S.forms 2) :
    (∑ i, ∫ w, P.realRead β i w) = P.integral β := by
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (Complex.volume_preserving_equiv_pi.symm _).integral_comp'
    (fun z => C.weight i i z * P.pull β i z ![1, Complex.I])

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
