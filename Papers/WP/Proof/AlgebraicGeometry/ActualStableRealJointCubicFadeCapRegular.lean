import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeCap

/-! Closed regularized curvature and the smooth angular correction on one chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Weak.Annuli Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


def fadeRegular (j : ℕ) (l : b₀) : V → Alt d₀ 2 :=
  (Physical.regular (stable_succ hr) 0 ((K.N.metrics.gauge 0 K.height).truncate j)).val.val (i₀ l)

theorem fade_regular_closed (j : ℕ) (l : b₀) {y : V} (hy : y ∈ (Y₀).chart (i₀ l)) :
    Differentials (K.fadeRegular j l) 0 y := by
  let R := Physical.regular (stable_succ hr) 0 ((K.N.metrics.gauge 0 K.height).truncate j)
  let D := (charts (stable_succ hr)).C
  have hu : y ∈ D.chart (i₀ l) := source_domain hr _ hy
  have he := (D.chartOpen (i₀ l)).eventually_mem hu
  have hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (R.val.val (i₀ l)) z :=
    he.mono fun _ hz => (R.val.property.1 _).contDiffAt ((D.chartOpen _).mem_nhds hz)
  refine (Differentials.smoothAt hs).congr .rfl ?_
  filter_upwards [he] with z hz
  rw [← D.differential_apply R.val _ hz, show D.differential 2 R.val = 0 from R.property]
  rfl

theorem fade_angle_derivative (ε : ℝ) (l : b₀) {y : V} (hy : y ∈ (Y₀).chart (i₀ l)) :
    Differentials (fun z => a⁻¹ • K.chartCorrection ε (i₀ l) z)
      ((localized hr t ε).curvature.val (i₀ l)) y := by
  let L := localized hr t ε
  let P := ContinuousLinearMap.compContinuousAlternatingMapCLM
    ℝ V ℂ ℝ (Fin 1) realChernCoefficient
  have he := ((Y₀).chartOpen (i₀ l)).eventually_mem hy
  have hs : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞ (L.localForm (i₀ l)) z :=
    he.mono fun _ hz => (L.smooth _).contDiffAt (((Y₀).chartOpen _).mem_nhds hz)
  have hf : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ ∞
      (fun x => realChernCoefficient.compContinuousAlternatingMap (L.localForm (i₀ l) x)) z :=
    hs.mono fun z hz => P.contDiff.contDiffAt.comp z hz
  refine (Differentials.smoothAt hf).congr ?_ ?_
  · filter_upwards with z
    rw [chartCorrection, inv_smul_smul₀ K.positive.ne']
  filter_upwards [he,hs] with z hz hu
  rw [L.curvature_apply _ hz, extDeriv_compContinuousAlternatingMap _ _ (hu.differentiableAt
    (by simp))]
  rfl

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
