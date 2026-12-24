import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneSimple
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionKernel

/-! The actual line connection on a finite parametrization of a complex curve. -/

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
variable {L : OpenComplexLineFrames S} (D : OpenComplexLineConnection S L)


def connection (i : ι) (z : ℂ) : ComplexOne :=
  (D.localForm (P.index i) (P.param i z)).compContinuousLinearMap (fderiv ℝ (P.param i) z)

theorem connection_smooth (i : ι) : ContDiff ℝ ∞ (P.connection D i) := by
  rw [← contDiffOn_univ]
  have h₁ := (D.smooth (P.index i)).comp (P.smooth i).contDiffOn
    (show MapsTo (P.param i) univ (S.chart (P.index i)) from fun z _ => P.lands i z)
  have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ (P.param i)) univ := fun z _ =>
    ((P.smooth i).contDiffAt.fderiv_right (by simp)).contDiffWithinAt
  exact contDiffOn_alternating_pullback _ _ h₁ h₂

theorem connection_curvature (i : ι) (z : ℂ) :
    realLineChernForm (P.connection D i) z = P.pull D.curvature i z := by
  have hd := ((D.smooth _).contDiffAt ((S.chartOpen _).mem_nhds (P.lands i z)))
    |>.differentiableAt (by simp)
  have he := extDeriv_pullback hd
    ((P.smooth i).contDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)) (by simp)
  unfold realLineChernForm pull connection
  rw [he,D.curvature_apply _ (P.lands i z)]
  rfl

theorem connection_change (i j : ι) (z : ℂ) (hz : z ∈ (C.change i j).source)
    (a : A) (ha : S.source a = P.index i) (hb : S.target a = P.index j)
    (ht : P.param i z ∈ S.overlap a)
    (he : S.arrow a ∘ P.param i =ᶠ[𝓝 z] P.param j ∘ C.change i j) :
    P.connection D i z = (P.connection D j (C.change i j z)).compContinuousLinearMap
      (fderiv ℝ (C.change i j) z) + complexLineGaugeForm (L.changeFrame a ∘ P.param i) z := by
  have h := D.changeLocal a _ ht
  have h0 : S.arrow a (P.param i z) = P.param j (C.change i j z) := he.eq_of_nhds
  rw [ha,hb,h0] at h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hh := ((S.smooth a).contDiffAt ((S.overlapOpen a).mem_nhds ht)).differentiableAt (by simp)
  have hp := (P.smooth i).differentiable (by simp) z
  have hg := ((L.smooth a).contDiffAt ((S.overlapOpen a).mem_nhds ht)).differentiableAt (by simp)
  rw [fderiv_comp z hh hp,fderiv_comp z ((P.smooth j).differentiable (by simp) _)
    ((C.holomorphic i j z hz).restrictScalars ℝ)] at hd
  unfold connection
  rw [h,complexLineGaugeForm_pullback _ _ _ hp hg]
  have hv := congrArg (fun M : ℂ →L[ℝ] RealModel d =>
    (D.localForm (P.index j) (P.param j (C.change i j z))).compContinuousLinearMap M) hd
  exact (map_add (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (fderiv ℝ (P.param i) z)) _ _).trans (congrArg (· + _) hv)

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
