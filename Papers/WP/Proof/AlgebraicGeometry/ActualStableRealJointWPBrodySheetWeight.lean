import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyCentre

/-! Read the hyperbolic metric using a local lift of the original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set IsManifold
open scoped Manifold ContDiff Topology UpperHalfPlane MatrixGroups
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface.Variation

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.GenuineChildCut WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.FilledComplex WP.V5.Local.ConformalWitness.CuspDiskFamily
open Collision (stable_succ dimension_succ)

local notation "K₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₊" => stable_succ hr
local notation "𝔻₀" => ball (0 : ℂ) 1
local notation "P₁" => actualWPPeripheral g n hr
local notation "SL₂" => SL(2, ℝ)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk Brody

variable {B : Scheme.{0}} (F : StableMarkedCurveFamily B g (n + 1))
    (r : unit B ≅ markedCotangent F 0)
local notation "σ" => F.prestable.marks 0
local notation "ε" => actualMarkedOpenEvaluation
local notation "π₀" => F.prestable.projection

variable (C : StableMarkedCurveFamily K₀ g (n + 1)) [Smooth C.prestable.projection]

local notation "half" => Brody.expand 0 (1 / 2)

theorem half_deriv : HasDerivAt (half) (1 / 2) 0 := by
  unfold Brody.expand
  simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul ((1 : ℂ) / 2)).const_add 0

set_option maxHeartbeats 700000 in
-- The Cayley scale and the inverse coordinate both enter the normalized branch.
theorem sheet_weight (U : UniformizesCurves hr) (l : unit K₀ ≅ markedCotangent C 0)
    (A : AtMark C) (c : Retained.Chart C 0) {t : ℂ → ℂ}
    (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 0) (ht' : deriv t 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 0, A.D.point (t z) = (sheet hr C ((half) z)).point) :
    cotangentWeight hr U l = ‖A.frameValue c l * deriv t 0‖ ^ 2 := by
  let b (z : ℂ) := (A.frameValue c l)⁻¹ * z
  have hb : AnalyticAt ℂ b 0 := analyticAt_const.mul analyticAt_id
  have hb₀ : b 0 = 0 := mul_zero _
  have hb' : deriv b 0 = (A.frameValue c l)⁻¹ :=
    ((hasDerivAt_id' (0 : ℂ)).const_mul _).deriv.trans (mul_one _)
  have hb₁ : deriv b 0 * A.frameValue c l = 1 := by
    rw [hb',inv_mul_cancel₀ (A.frame_nonzero c l)]
  obtain ⟨w,hw,hw₀,hw',hu⟩ := inverse_parameter ht ht₀ ht' hb hb₀
  let T := (centreLift hr C).toSL2R
  let a := (half) ∘ w
  have hh : AnalyticAt ℂ a 0 :=
    (show AnalyticAt ℂ (half) (w 0) by unfold Brody.expand; fun_prop).comp hw
  have h₂ : deriv a 0 = 1 / 2 * ((deriv t 0)⁻¹ * (A.frameValue c l)⁻¹) := by
    have hd : HasDerivAt (half) (1 / 2) (w 0) := hw₀.symm ▸ half_deriv
    rw [← hb',← hw']
    exact (hd.comp (0 : ℂ) hw.differentiableAt.hasDerivAt).deriv
  have hc : a 0 = 0 := by simp [a,hw₀,Brody.expand]
  have hn := A.frame_nonzero c l
  have hh' : deriv a 0 ≠ 0 :=
    h₂.trans_ne (mul_ne_zero (by norm_num) (mul_ne_zero (inv_ne_zero ht') (inv_ne_zero hn)))
  have hh₁ : NormalizedBranch hr (uniformizes hr) (F := C) l (Beltrami.upper T ∘ a) := by
    obtain ⟨hk,hk'⟩ := Sphere.upper_analytic T
    rw [←hc] at hk
    refine ⟨hk.comp hh,?_,A,c,b,hb₀,hb,hb₁,?_⟩
    · rw [deriv_comp 0 hk.differentiableAt hh.differentiableAt,hc]
      exact mul_ne_zero hk' hh'
    have hw₁ := hw.continuousAt.tendsto
    rw [hw₀] at hw₁
    filter_upwards [hw₁.eventually he,
      hu,hb.continuousAt.eventually (ball_mem_nhds (b 0) A.D.pos)] with v hv hv' hq
    refine ⟨diskLift T (a v),rfl,?_⟩
    rw [←forget_param hr C]
    have hv₁ : parametrization h₊ (C := C) A.D (b v) = sheet hr C (a v) := by
      apply Surface.ext
      rw [hb₀] at hq
      rw [param_point h₊ A.D hq,← hv']
      exact hv
    rw [hv₁]
    exact (develop hr (uniformizes hr) (retainedCurve hr C)).apply_symm_apply _
  rw [normalized_weight hr (F := C) (uniformizes hr) U l hh₁ (upper_branch T hc hh').1,
    Real.exp_log (by have := norm_pos_iff.mpr hh'; positivity)]
  rw [h₂,norm_mul,norm_mul,norm_inv,norm_inv,norm_mul]
  norm_num
  have hp := norm_ne_zero_iff.mpr hn
  have hp' := norm_ne_zero_iff.mpr ht'
  field_simp

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
