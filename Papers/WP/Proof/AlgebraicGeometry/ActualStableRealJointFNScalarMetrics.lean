import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNScalarJump

/-! Every potential with the weighted transition rule is realized by genuine Hermitian metrics. -/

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

namespace Scalar
variable {hr} {L : Fin n → ℝ} (P : Scalar hr L)
local notation "C" => complexAtlas hr
local notation "Arr" => Arrow (comparisons hr)
local notation "N" => referenceMetrics hr

def shift (i : Idx) (z : Model d₀) :=
  (P.value i ((complexify d₀).symm z) -
    (N).weight L i ((complexify d₀).symm z)) / (2 * Real.pi ^ 2)

theorem shift_invariant (a : Arr) (z : Model d₀) (h : z ∈ (C).overlap a) :
    P.shift ((C).source a) z = P.shift ((C).target a) ((C).arrow a z) := by
  rw [shift,shift,P.transform a z h,(N).transform hr L a z h,add_sub_add_right_eq_sub]

def metrics : Metrics hr where
  marked := (N).marked
  logarithmic := {
    normSq := fun i z => (N).logarithmic.normSq i z * Real.exp (P.shift i z)
    positive i z hz := mul_pos ((N).logarithmic.positive _ _ hz) (Real.exp_pos _)
    smooth i z hz := by
      have h₁ := (N).logarithmic.smooth i
      have h₂ : (complexify d₀).symm z ∈ smoothOpen hr i := hz
      have h₃ := (P.smooth i _ h₂).sub ((N).smooth_weight L i h₂)
      have hs : ContDiffAt ℝ ∞ (P.shift i) z :=
        (h₃.comp z (complexify d₀).symm.contDiff.contDiffAt).div_const _
      exact (h₁ z hz).mul hs.exp.contDiffWithinAt
    compatible a z hz := by
      rw [(N).logarithmic.compatible a z hz,P.shift_invariant a z hz,mul_assoc] }

theorem weight_eq (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    P.metrics.weight L i x = P.value i x := by
  have hp := (N).logarithmic.positive i _ ((valid_iff hr i x).mpr hx)
  let a := 2 * Real.pi ^ 2
  have he : logWeight hr _ P.metrics.logarithmic i x =
      logWeight hr _ (N).logarithmic i x + (P.value i x - (N).weight L i x) / a := by
    change Real.log ((N).logarithmic.normSq i (complexify _ x) *
      Real.exp (P.shift i (complexify _ x))) = _
    rw [Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp,shift,
      ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [Metrics.weight,he,mul_add,mul_div_cancel₀ _ (by positivity : a ≠ 0)]
  change _ + _ + (∑ k, L k ^ 2 / 2 * logWeight hr _ ((N).marked k) i x) = _
  rw [Metrics.weight]
  abel

theorem connection_eq (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    (P.metrics.connections.potential L).form i x = dc (rotation d₀) (P.value i) x := by
  have h : P.metrics.weight L i =ᶠ[𝓝 x] P.value i :=
    ((smooth_open hr i).eventually_mem hx).mono fun _ hy => P.weight_eq i hy
  rw [P.metrics.form_weight L i hx,dc,dc,h.fderiv_eq]

theorem curvature_eq (i : Idx) {x : V} (hx : x ∈ smoothOpen hr i) :
    P.metrics.curvature L i x = extDeriv (dc (rotation d₀) (P.value i)) x := by
  have h : (P.metrics.connections.potential L).form i =ᶠ[𝓝 x] dc (rotation d₀) (P.value i) :=
    ((smooth_open hr i).eventually_mem hx).mono fun _ hy => P.connection_eq i hy
  exact (P.metrics.connections.derivative L i hx).symm.trans h.extDeriv_eq

end Scalar
end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
