import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNModerateComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSymbolLogCurvature

/-! Recover the real Chern connection directly from each local logarithmic metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving ContinuousAlternatingMap
namespace SmoothCurves
local notation "R" => comparisons hr

def rotation (d : ℕ) : RealModel d →L[ℝ] RealModel d :=
  (complexify d).symm.toContinuousLinearMap.comp
    ((Hermitian.J d).comp (complexify d).toContinuousLinearMap)

variable (M : OpenComplexLineFrames (diagram (comparisons hr)))
  (u : Hermitian.Metric (SmoothCurves.line hr M))

def logWeight (i : Idx) (x : V) := Real.log (u.normSq i (complexify d₀ x))

theorem logWeight_smooth (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    ContDiffAt ℝ ∞ (logWeight hr M u i) x := by
  have h := (valid_iff hr i x).mpr hx
  have hd := (u.smooth i).contDiffAt ((valid_open hr i).mem_nhds h)
  exact (hd.log (u.positive i _ h).ne').comp x (complexify d₀).contDiff.contDiffAt

theorem real_chern (hol : ∀ a, AnalyticOnNhd ℂ (M.changeFrame a) ((diagram R).overlap a))
    (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    (chern hr M u hol).realForm i x = dc (rotation d₀) (logWeight hr M u i) x := by
  let t := complexify d₀ x
  let f : Model d₀ → ℝ := fun z => Real.log (u.normSq i z)
  have h := (valid_iff hr i x).mpr hx
  have hd : DifferentiableAt ℝ f t :=
    (((u.smooth i).contDiffAt ((valid_open hr i).mem_nhds h)).log
      (u.positive i _ h).ne').differentiableAt (by simp)
  have he : (fun z => (Real.exp (f z) : ℂ)) =ᶠ[𝓝 t] fun z => (u.normSq i z : ℂ) := by
    filter_upwards [(valid_open hr i).eventually_mem h] with z hz
    unfold f
    rw [Real.exp_log (u.positive i z hz)]
  have he' : Hermitian.form (u.normSq i) t =
      Hermitian.form (fun z => Real.exp (f z)) t := by
    unfold Hermitian.form complexLineGaugeForm
    dsimp only
    rw [he.eq_of_nhds,he.fderiv_eq]
  have hf : logWeight hr M u i = f ∘ complexify d₀ := rfl
  apply ContinuousAlternatingMap.ext
  intro v
  change realChernCoefficient (Hermitian.form (u.normSq i) t (fderiv ℝ (complexify d₀) x ∘ v)) = _
  rw [he']
  change realChernCoefficient.compContinuousAlternatingMap
    (Hermitian.form (fun z => Real.exp (f z)) t) (fderiv ℝ (complexify d₀) x ∘ v) = _
  rw [exp_form hd,dc_apply,hf,dc_apply,fderiv_comp x hd (complexify d₀).differentiableAt,
    (complexify d₀).hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  change _ = (4 * Real.pi)⁻¹ * fderiv ℝ f t
    (complexify d₀ ((complexify d₀).symm (Hermitian.J d₀ (complexify d₀ (v 0)))))
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rfl

end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
