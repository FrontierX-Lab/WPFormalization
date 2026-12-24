import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneDivisor

/-! The regularized connection in divisor coordinates is a global one-form. -/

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


open Radial
variable {L : OpenComplexLineFrames S}


variable {P} (B : Divisor P L) (D : OpenComplexLineConnection S L)

namespace Divisor

def form (i : ι) :=
  regular (B.radius i) (B.order i) (B.unit i) (P.connection D i)

theorem smooth_form (i : ι) : ContDiff ℝ ∞ (B.form D i) := by
  rw [contDiff_iff_contDiffAt]
  exact fun z => regular_smooth (B.pos i) (B.order i) (P.connection_smooth D i).contDiffAt
    (B.smooth i).contDiffAt (B.live i z)

theorem form_change (i j : ι) (z : ℂ) (hz : z ∈ (C.change i j).source) :
    B.form D i z = (B.form D j (C.change i j z)).compContinuousLinearMap
      (fderiv ℝ (C.change i j) z) := by
  by_cases h : i = j
  · subst j
    have he := B.self i z hz
    rw [he.fderiv_eq,he.eq_of_nhds]
    simp
    rfl
  obtain ⟨a,ha,hb,ht,he,hs⟩ := B.move i j z h hz
  obtain ⟨hi,hj⟩ := B.away i j z h hz
  have hi' := fun e => norm_pos_iff.mp ((B.pos i).trans (hi e))
  have hj' := fun e => norm_pos_iff.mp ((B.pos j).trans (hj e))
  have hgi := (B.smooth i).differentiable (by simp) z
  have hgj := (B.smooth j).differentiable (by simp) (C.change i j z)
  have hg := ((L.smooth a).contDiffAt ((S.overlapOpen a).mem_nhds ht)).differentiableAt (by simp)
  have hv := gauge_congr hs
  erw [complexLineGaugeForm_mul (L.changeFrame a ∘ P.param i) _
    (hg.comp z ((P.smooth i).differentiable (by simp) z))
    (localSection_diff hgi hi') (L.nonzero a _ ht) (localSection_live (B.live i z) hi'),
    complexLineGaugeForm_pullback _ _ _ ((C.holomorphic i j z hz).restrictScalars ℝ)
      (localSection_diff hgj hj')] at hv
  unfold form
  rw [regular_outside (B.pos i) _ hgi (B.live i z) hi,
    regular_outside (B.pos j) _ hgj (B.live j _) hj,
    P.connection_change D i j z hz a ha hb ht he,add_assoc,hv]
  rfl

end Divisor

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
