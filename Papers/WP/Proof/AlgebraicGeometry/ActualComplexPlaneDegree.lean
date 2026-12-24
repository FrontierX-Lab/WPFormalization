import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneAtlasStokes

/-! Pullback along local parametrizations of a fibre in the source charts. -/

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


theorem integral_sub (α β : S.forms 2) :
    P.integral (α - β) = P.integral α - P.integral β := by
  unfold integral Cover.integral
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← MeasureTheory.integral_sub (P.integrable α i) (P.integrable β i)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← mul_sub]
  rfl

variable {L : OpenComplexLineFrames S}

def degree (D : OpenComplexLineConnection S L) : ℝ := P.integral D.curvature

theorem degree_eq (D D' : OpenComplexLineConnection S L) : P.degree D = P.degree D' := by
  have he := P.stokes (D.differenceForm D')
  rw [D.differential_differenceForm D',P.integral_sub] at he
  exact sub_eq_zero.mp he

open Collision.Weight

theorem degree_read (D : OpenComplexLineConnection S L) : P.degree D =
    C.integral (fun i => readDisk D (P.index i) (P.param i)) := by
  unfold degree integral Cover.integral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg (C.weight i i z * ·)
  apply congrArg (D.curvature.val (P.index i) (P.param i z))
  funext j
  fin_cases j <;> rfl

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
