import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneStokes
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionTransverse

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


/-- Parametrizations may be extended smoothly away from the supports of all the
cutoffs. Their maps to the source atlas are required to agree on overlap germs. -/
structure Parametrization (C : Cover ι) (S : OpenSmoothChartArrows I A (RealModel d)) where
  index : ι → I
  param : ι → ℂ → RealModel d
  smooth : ∀ i, ContDiff ℝ ∞ (param i)
  lands : ∀ i z, param i z ∈ S.chart (index i)
  compatible : ∀ i j z, z ∈ (C.change i j).source →
    ∃ a : A, S.source a = index i ∧ S.target a = index j ∧ param i z ∈ S.overlap a ∧
      S.arrow a ∘ param i =ᶠ[𝓝 z] param j ∘ C.change i j

namespace Parametrization

variable (P : Parametrization C S) {n : ℕ} (β : S.forms n)

def pull (i : ι) (z : ℂ) : ℂ [⋀^Fin n]→L[ℝ] ℝ :=
  (β.val (P.index i) (P.param i z)).compContinuousLinearMap (fderiv ℝ (P.param i) z)

theorem smooth_pull (i : ι) : ContDiff ℝ ∞ (P.pull β i) := by
  rw [← contDiffOn_univ]
  have h₁ := (β.property.1 (P.index i)).comp (P.smooth i).contDiffOn
    (show MapsTo (P.param i) univ (S.chart (P.index i)) from fun z _ => P.lands i z)
  have h₂ : ContDiffOn ℝ ∞ (fderiv ℝ (P.param i)) univ := fun z _ =>
    ((P.smooth i).contDiffAt.fderiv_right (by simp)).contDiffWithinAt
  exact contDiffOn_alternating_pullback _ _ h₁ h₂

theorem pull_change (i j : ι) (z : ℂ) (hz : z ∈ (C.change i j).source) :
    P.pull β i z = (P.pull β j (C.change i j z)).compContinuousLinearMap
      (fderiv ℝ (C.change i j) z) := by
  obtain ⟨a,ha,hb,ht,he⟩ := P.compatible i j z hz
  have h := β.property.2.2 a _ ht
  have h0 : S.arrow a (P.param i z) = P.param j (C.change i j z) := he.eq_of_nhds
  rw [ha,hb,h0] at h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  have hh := ((S.smooth a).contDiffAt ((S.overlapOpen a).mem_nhds ht)).differentiableAt (by simp)
  rw [fderiv_comp z hh ((P.smooth i).differentiable (by simp) z),
    fderiv_comp z ((P.smooth j).differentiable (by simp) _)
      ((C.holomorphic i j z hz).restrictScalars ℝ)] at hd
  unfold pull
  rw [h]
  exact congrArg (fun L : ℂ →L[ℝ] RealModel d =>
    (β.val (P.index j) (P.param j (C.change i j z))).compContinuousLinearMap L) hd

theorem pull_derivative (i : ι) (z : ℂ) :
    P.pull (S.differential n β) i z = extDeriv (P.pull β i) z := by
  have hd := (S.smoothAt β _ (P.lands i z)).differentiableAt (by simp)
  unfold pull
  rw [S.differential_apply β _ (P.lands i z)]
  exact (extDeriv_pullback hd ((P.smooth i).contDiffAt.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp))
    (by simp)).symm

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
