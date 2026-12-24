import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFreeze

/-! Liouville's equation on the total space from independently developed fibres. -/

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
namespace Boundary


open Physical.Liouville Relative
variable {d : ℕ}
local notation "B" => Model d × ℂ
local notation "J" => Hermitian.J d
local notation "K" => prodJ (J)
local notation "u" => ver (Model d) 1
local notation "v" => ver (Model d) Complex.I
variable {z : ℂ} {φ : Model d × ℂ → ℝ} {p : Model d × ℂ}

variable {W : Model d × ℂ → ℝ}
local notation "Z" => (ver (Model d) 1, ver (Model d) Complex.I)

theorem frozen_identity (hs : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ φ y) {b : ℂ → ℂ}
    (hb : ∀ᶠ w in 𝓝 p.2, AnalyticAt ℂ b w ∧ PullMetric (φ (p.1, w)) b w) :
    Liouville.mixed Z Z (asComplex φ) p = area (asComplex φ) p := by
  obtain ⟨f, hf, he⟩ := extend_germ hs
  let a := f ∘ freeze p.1
  have ha : ContDiff ℝ ∞ a := hf.comp (contDiff_const.prodMk contDiff_snd)
  have ht : Tendsto (freeze p.1) (𝓝 p) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds (continuous_snd.tendsto p)
  have hp : HalfPlaneMetric a p := by
    refine ⟨b ∘ Prod.snd, ?_⟩
    filter_upwards [ht.eventually he, (continuous_snd.tendsto p).eventually hb] with y hy hy'
    rw [show a y = φ (p.1, y.2) from hy]
    exact ⟨(hy'.1.contDiffAt.restrict_scalars ℝ).comp _ contDiffAt_snd, hy'.2⟩
  have hm := (hyperbolic_chart ha hp).2.2.self_of_nhds
  change Liouville.mixed Z Z (asComplex f ∘ freeze p.1) p = _ at hm
  rw [freeze_mixed p.1 _ (fun _ => asComplex_smooth hf.contDiffAt)] at hm
  have hg : asComplex f =ᶠ[𝓝 p] asComplex φ := he.mono fun _ h => congrArg Complex.ofReal h
  have hh := dz_congr (dz_germ (mirror Z) hg) Z
  rw [Liouville.mixed, ← hh, Liouville.area, ← hg.self_of_nhds]
  exact hm

theorem native_germ {G : B → ℝ} (h : G =ᶠ[𝓝 p] W) :
    nativeLog G =ᶠ[𝓝 p] nativeLog W := by
  have hd (w : B) : dir w G =ᶠ[𝓝 p] dir w W :=
    h.eventuallyEq_nhds.mono fun _ he =>
      congrArg (fun f : B →L[ℝ] ℝ => f w) (he.fderiv_eq (𝕜 := ℝ))
  filter_upwards [(hd (product (J) u)).eventuallyEq_nhds, (hd (product (J) v)).eventuallyEq_nhds]
    with q hu hv
  simp only [nativeLog, hessian, dir, hv.fderiv_eq (𝕜 := ℝ), hu.fderiv_eq (𝕜 := ℝ)]

theorem local_leaf_metric (hw : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ W q) (hg : LeafGauge W p) :
    ContDiffAt ℝ ∞ (nativeLog W) p ∧
    ∃ b : ℂ → ℂ, ∀ᶠ w in 𝓝 p.2, AnalyticAt ℂ b w ∧ PullMetric (nativeLog W (p.1, w)) b w := by
  obtain ⟨f, hf, he⟩ := extend_germ hw
  have ht : Tendsto (fun w => (p.1, w)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hf' : LeafGauge f p := by
    obtain ⟨a, b, c, h⟩ := hg
    refine ⟨a, b, c, ?_⟩
    filter_upwards [h, ht.eventually he] with w hw' hv
    rw [show f (p.1, w) = _ from hv]
    exact hw'
  obtain ⟨hs, b, hb⟩ := leaf_metric hf hf'
  refine ⟨hs.congr_of_eventuallyEq (native_germ he).symm, b, ?_⟩
  filter_upwards [hb, ht.eventually (native_germ he)] with w hw' hv
  rw [← show nativeLog f (p.1, w) = _ from hv]
  exact hw'

theorem leaf_liouville (hw : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ W q)
    (hg : ∀ᶠ q in 𝓝 p, LeafGauge W q) : Equation Z (asComplex (nativeLog W)) p := by
  have hs := (hw.eventually_nhds.and hg).mono fun _ h => local_leaf_metric h.1 h.2
  have ht := hs.mono fun _ h => h.1
  refine ⟨ht.mono fun _ h => asComplex_smooth h, Eventually.of_forall
    (fun _ => Complex.conj_ofReal _), ?_⟩
  filter_upwards [ht.eventually_nhds, hs] with y hy hy'
  exact frozen_identity hy hy'.2.choose_spec

end Boundary
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
