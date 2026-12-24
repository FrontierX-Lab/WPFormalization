import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSizeDescent

/-! Two derivatives of logarithmic sizes from an upper bound on normalized ratios. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


def JetBound (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ (d : ℝ → ℝ) (e : ℝ), (∀ᶠ t in 𝓝 0, HasDerivAt f (d t) t) ∧
    HasDerivAt d e 0 ∧ ‖d 0‖ ≤ B ∧ ‖e‖ ≤ 2 * B

theorem jet_estimate {f : ℝ → ℝ} {B : ℝ} (h : JetBound f B) :
    ‖deriv f 0‖ ≤ B ∧ ‖deriv (deriv f) 0‖ ≤ 2 * B := by
  obtain ⟨d,e,hd,he,h₁,h₂⟩ := h
  have ht : deriv f =ᶠ[𝓝 0] d := hd.mono fun _ h => h.deriv
  rwa [ht.self_of_nhds,ht.deriv_eq,he.deriv, and_iff_right h₁]

def ratioBound (B : ℝ) := (B + 1) + (B + 1) ^ 2

def RatioDisc (f : ℝ → ℝ) (B : ℝ) : Prop :=
  0 < f 0 ∧ ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖G z‖ ≤ B) ∧
    ∀ᶠ t in 𝓝 (0:ℝ), f t / f 0 = (G t).re

theorem jet_log {f : ℝ → ℝ} {B : ℝ} (h : RatioDisc f B) :
    JetBound (Real.log ∘ f) (ratioBound B) := by
  obtain ⟨h₀,G,hg,hb,he⟩ := h
  let q := fun t => f t / f 0
  have hz : q 0 = 1 := div_self h₀.ne'
  have ho : DiscOscillation q (B + 1) := by
    refine ⟨fun z => G z - 1,hg.sub_const _,fun z h => ?_,?_⟩
    · exact (norm_sub_le _ _).trans (add_le_add (hb z h) (norm_one.le))
    filter_upwards [he] with t ht
    rw [hz,Complex.sub_re,Complex.one_re]
    exact congrArg (· - 1) ht
  obtain ⟨h₁,h₂⟩ := disc_estimate ho
  have hd := hg.differentiableOn
  have hc : ContDiffAt ℂ ∞ G 0 :=
    (hd.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
  have hq : ContDiffAt ℝ ∞ q 0 := by
    have h' : ContDiffAt ℝ ∞ G ((0:ℝ):ℂ) := by
      rw [Complex.ofReal_zero]
      exact hc.restrict_scalars ℝ
    exact (Complex.reCLM.contDiff.contDiffAt.comp 0
      (h'.comp 0 Complex.ofRealCLM.contDiff.contDiffAt)).congr_of_eventuallyEq he
  have ha := (hq.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)
  have hn : ∀ᶠ t in 𝓝 0, q t ≠ 0 :=
    hq.continuousAt.eventually_ne (hz ▸ one_ne_zero)
  have hl : (Real.log ∘ f) =ᶠ[𝓝 0] (fun t => Real.log (q t) + Real.log (f 0)) := by
    filter_upwards [hn] with t ht
    have hf : f t ≠ 0 := left_ne_zero_of_mul (show f t * (f 0)⁻¹ ≠ 0 by
      rw [← div_eq_mul_inv]; exact ht)
    simp [q,Real.log_div hf h₀.ne']
  have hv := hq.differentiableAt (by simp)
  have hw := (hq.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have hs := hw.hasDerivAt.div hv.hasDerivAt hn.self_of_nhds
  rw [hz,mul_one,one_pow,div_one] at hs
  refine ⟨deriv q / q,_,?_,hs,?_,?_⟩
  · filter_upwards [ha,hn,eventually_eventually_nhds.mpr hl] with t ht hn' hl'
    exact (((ht.differentiableAt one_ne_zero).hasDerivAt.log hn').add_const
      (Real.log (f 0))).congr_of_eventuallyEq hl'
  · rw [Pi.div_apply,hz,div_one,ratioBound]
    exact h₁.trans (le_add_of_nonneg_right (sq_nonneg _))
  apply (norm_sub_le _ _).trans
  rw [norm_mul,← sq]
  have hp := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  unfold ratioBound
  linarith [sq_nonneg (B + 1)]


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
