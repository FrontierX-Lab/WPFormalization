import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowQuadraticBound
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowHorizontal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspPolydisk

/-! Translation of the true horizontal lift by an analytic moving section. -/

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
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus
open Drop.Several
open scoped ComplexConjugate

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {m : ℕ}
local notation "B" => Model m × ℂ
local notation "J₄" => Hermitian.J m
local notation "K" => prodJ (Hermitian.J m)
local notation "A₄" => ver (Model m) 1
local notation "B₄" => ver (Model m) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
open Physical.Liouville.Puncture
variable {x : Model m} {z : ℂ} {σ : Model m → ℂ} {f g : Model m × ℂ → ℝ} (v : Model m)
local notation "Λ" q:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex q)

theorem shift_lift (ha : AnalyticAt ℂ σ x) (h₀ : σ x = 0)
    (hf : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ f p)
    (hg : ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ g p)
    (hq : Equation Z₄ (asComplex f) (x, z)) (hr : Equation Z₄ (asComplex g) (x, z))
    (he : f =ᶠ[𝓝 (x, z)] fun p => g (p.1, σ p.1 + p.2)) :
    (Λ g) (x, z) - fderiv ℂ σ x v = (Λ f) (x, z) := by
  obtain ⟨a, ha', ea⟩ := extend_germ hf
  obtain ⟨b, hb', eb⟩ := extend_germ hg
  let c := fun p : B => σ p.1 + p.2
  let T := Many.leafMove c
  have hc : AnalyticAt ℂ c (x, z) := (ha.comp analyticAt_fst).add analyticAt_snd
  have hT : AnalyticAt ℂ T (x, z) := analyticAt_fst.prod hc
  have hT₀ : T (x, z) = (x, z) := Prod.ext rfl (show σ x + z = z by rw [h₀,zero_add])
  have ht := hT.continuousAt.tendsto
  rw [hT₀] at ht
  have hh : a =ᶠ[𝓝 (x, z)] b ∘ T := ea.trans (he.trans (eb.symm.comp_tendsto ht))
  have he' : Gauge K a b T (x, z) := by
    refine ⟨0,0,contDiff_const,contDiff_const,by rwa [add_zero],?_⟩
    exact Eventually.of_forall fun p w => by simp [dir]
  have hq' {u w : B → ℝ} (hu : ContDiff ℝ ∞ u) (eu : u =ᶠ[𝓝 (x, z)] w)
      (hw : Equation Z₄ (asComplex w) (x, z)) :
      Equation Z₄ (asComplex u) (x, z) ∧ (Λ u) (x, z) = (Λ w) (x, z) := by
    have e : asComplex u =ᶠ[𝓝 (x, z)] asComplex w := eu.fun_comp Complex.ofReal
    exact ⟨⟨Eventually.of_forall fun _ => asComplex_smooth hu.contDiffAt,
      Eventually.of_forall fun _ => Complex.conj_ofReal _,
      (mixed_germ e _ _).trans (hw.2.2.trans (e.symm.fun_comp Complex.exp))⟩,
      (Liouville.lift_germ e _ _).self_of_nhds⟩
  obtain ⟨h₁,h₁'⟩ := hq' ha' ea hq
  obtain ⟨h₂,h₂'⟩ := hq' hb' eb hr
  have hn : deriv (fibreMap c (x, z)) z ≠ 0 := by
    change deriv (fun w => σ x + w) z ≠ 0
    rw [((hasDerivAt_id' z).const_add (σ x)).deriv]
    exact one_ne_zero
  have h := horizontal_map v hc hn ha' hb' he' h₁ (show Equation _ _ (T (x, z)) by
    rw [hT₀]; exact h₂)
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℂ (Model m) ℂ) (x, z) :=
    hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℂ (Model m) ℂ) (x, z) :=
    hasFDerivAt_snd
  have hd := hfst.prodMk ((ha.differentiableAt.hasFDerivAt.comp (x, z) hfst).add hsnd)
  change fderiv ℝ T (x, z) (v, (Λ a) (x, z)) = (v, (Λ b) (T (x, z))) at h
  rw [hT₀,h₁',h₂',hT.differentiableAt.fderiv_restrictScalars ℝ,
    show fderiv ℂ T (x, z) = _ from hd.fderiv] at h
  have hl : fderiv ℂ σ x v + (Λ f) (x, z) = (Λ g) (x, z) := congrArg Prod.snd h
  rw [← hl,add_sub_cancel_left]

theorem cusp_log_factor :
    ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ * Real.log ‖z‖ ^ 2 ≤ 1 := by
  have h := ((Real.continuous_mul_log.comp continuous_norm.sqrt).pow 2).continuousAt
    (x := (0 : ℂ))
  have ht : Tendsto (fun z : ℂ => 4 * (Real.sqrt ‖z‖ * Real.log (Real.sqrt ‖z‖)) ^ 2)
      (𝓝 0) (𝓝 0) := by
    simpa using h.tendsto.const_mul (4 : ℝ)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with z hz
  calc
    _ = 4 * (Real.sqrt ‖z‖ * Real.log (Real.sqrt ‖z‖)) ^ 2 := by
      rw [← Real.sq_sqrt (norm_nonneg z),Real.log_pow,Real.sqrt_sq (Real.sqrt_nonneg _)]
      push_cast
      ring
    _ ≤ _ := le_of_lt hz

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
