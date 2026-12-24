import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanIntegralAtlas

/-! Cauchy bounds for a centered real observation and the second derivative along a curved path. -/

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


def DiscOscillation (f : ℝ → ℝ) (B : ℝ) : Prop :=
  ∃ G : ℂ → ℂ, DiffContOnCl ℂ G (Metric.ball 0 1) ∧
    (∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖G z‖ ≤ B) ∧
    ∀ᶠ t in 𝓝 (0 : ℝ), f t - f 0 = (G t).re

theorem disc_estimate {f : ℝ → ℝ} {B : ℝ} (h : DiscOscillation f B) :
    ‖deriv f 0‖ ≤ B ∧ ‖deriv (deriv f) 0‖ ≤ 2 * B := by
  obtain ⟨G,hg,hb,he⟩ := h
  have hz : (0 : ℂ) ∈ Metric.ball (0:ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hd := hg.differentiableOn
  have hs : ContDiffAt ℂ ∞ G 0 :=
    (hd.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds hz)
  have he' : deriv f =ᶠ[𝓝 0] fun t : ℝ => (deriv G t).re := by
    have ht : ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ) ∈ Metric.ball (0:ℂ) 1 := by
      apply Complex.continuous_ofReal.continuousAt.eventually
      exact Metric.isOpen_ball.eventually_mem (by simp)
    filter_upwards [ht,eventually_eventually_nhds.mpr he] with t ht' he''
    have hp := (hd.differentiableAt (Metric.isOpen_ball.mem_nhds ht')).hasDerivAt
    apply HasDerivAt.deriv
    apply (hp.real_of_complex.add_const (f 0)).congr_of_eventuallyEq
    filter_upwards [he''] with s hq
    exact (sub_eq_iff_eq_add.mp hq)
  have hv : HasDerivAt (deriv G) (deriv (deriv G) 0) ((0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact ((hs.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)).hasDerivAt
  have h₁ := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hg hb
  have h₂ := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 zero_lt_one hg hb
  constructor
  · simp only [he'.self_of_nhds,Complex.ofReal_zero,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by simpa using h₁)
  rw [he'.deriv_eq,hv.real_of_complex.deriv,Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  norm_num [iteratedDeriv_succ,Nat.factorial] at h₂
  exact h₂

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {γ : ℝ → E}

theorem curved_derivative (hf : ContDiffAt ℝ ∞ f (γ 0)) (hg : ContDiffAt ℝ ∞ γ 0) :
    deriv (f ∘ γ) 0 = fderiv ℝ f (γ 0) (deriv γ 0) ∧
    deriv (deriv (f ∘ γ)) 0 =
      fderiv ℝ (fderiv ℝ f) (γ 0) (deriv γ 0) (deriv γ 0) +
        fderiv ℝ f (γ 0) (deriv (deriv γ) 0) := by
  have he : deriv (f ∘ γ) =ᶠ[𝓝 0] (fun t => fderiv ℝ f (γ t) (deriv γ t)) := by
    filter_upwards [hg.continuousAt.eventually ((hf.of_le
      (show 1 ≤ ∞ by simp)).eventually (by simp)),
      (hg.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with t ht hs
    exact ((ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (hs.differentiableAt one_ne_zero).hasDerivAt).deriv
  refine ⟨he.self_of_nhds,?_⟩
  rw [he.deriv_eq]
  have h₁ := (hf.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  have h₂ := (hg.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)
  exact ((h₁.hasFDerivAt.comp_hasDerivAt 0 (hg.differentiableAt (by simp)).hasDerivAt).clm_apply
    h₂.hasDerivAt).deriv


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
