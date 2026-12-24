import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinIntegral

/-! A maximum principle for local real parts, with no connectivity requirement. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

open scoped Real
open Forget.Fibre Physical.Liouville Surface WP.Geometry.Prestable
local notation "k₀" => Spec (CommRingCat.of ℂ)
open Metric WP.Geometry.ComponentStability
open scoped Manifold

namespace Thin

variable {hr} (μ : SourceMetric hr) (U : UniformizesCurves hr)
    (R : StableMarkedCurveFamily k₀ g n) [Smooth R.prestable.projection]
    (S : Forget.Fibre.System (forget hr) R) (k : Fin S.size)
local notation "Dₖ" => System.disk S k
local notation "Wₖ" => System.weight S k k
open Moving.FibreIntegral

open Relative

theorem peak_open {F : ℂ → ℝ} {z : ℂ} (h : LogFrame F z) (hm : IsLocalMax F z) :
    ∀ᶠ w in 𝓝 z, F w = F z := by
  obtain ⟨u,hu,he⟩ := h
  have he' := he.self_of_nhds
  have ht : IsLocalMax (norm ∘ Complex.exp ∘ u) z := by
    filter_upwards [hm,he] with w hw h'
    change F w ≤ F z at hw
    rw [h',he'] at hw
    simp only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp]
    linarith
  have h₁ := Complex.norm_eventually_eq_of_isLocalMax
    (hu.cexp.eventually_analyticAt.mono fun _ hx => hx.differentiableAt) ht
  filter_upwards [h₁, he] with w hw h'
  rw [h',he']
  simp only [Function.comp_apply,Complex.norm_exp,Real.exp_eq_exp] at hw
  rw [hw]

theorem peak_bound {F : ℂ → ℝ} {s : Set ℂ} {B : ℝ}
    (hs : IsCompact s) (hc : ContinuousOn F s)
    (hf : ∀ z ∈ s, B < F z → s ∈ 𝓝 z ∧ LogFrame F z) :
    ∀ z ∈ s, F z ≤ B := by
  intro z hz
  by_contra! h
  obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn ⟨z,hz⟩ hc
  have hB : B < F x := h.trans_le (hm hz)
  have : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let T := {y : s | F y.val = F x}
  have hT : IsCompact T :=
    (isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc) continuous_const).isCompact
  obtain ⟨y, hy, hmax⟩ := hT.exists_isMaxOn ⟨⟨x,hx⟩,rfl⟩
    (Complex.continuous_re.comp continuous_subtype_val).continuousOn
  have he : F y.val = F x := hy
  obtain ⟨hw,hl⟩ := hf y.val y.property (hB.trans_eq he.symm)
  have hm' : IsLocalMax F y.val := by
    filter_upwards [hw] with w h'
    exact (hm h').trans_eq he.symm
  have hpeak := peak_open hl hm'
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (hpeak.and hw)
  let w := y.val + ((r / 2 : ℝ) : ℂ)
  have hdist : dist w y.val < r := by
    rw [dist_eq_norm,show w - y.val = ((r / 2 : ℝ) : ℂ) by simp [w],
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨he',hw'⟩ := hr' hdist
  have hle : w.re ≤ y.val.re := hmax (a := ⟨w,hw'⟩) (he'.trans he)
  simp only [w,Complex.add_re,Complex.ofReal_re] at hle
  linarith

end Thin
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
