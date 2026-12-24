import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereFibreDiskParameter
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathParam
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathAlign

/-! The actual cotangent norm read on the family of centered universal disks. -/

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

variable {j : Index (families (stable_succ hr))} {x : Model (WP.dimension g (n + 1))}
  (hx : x ∈ (domains (stable_succ hr) j).coordinates.domain)
  [Smooth ((domains (stable_succ hr)).curve j x).prestable.projection]
  (S : System (Drop.forget (stable_succ hr)) ((domains (stable_succ hr)).curve j x))
  (i k : Fin S.size) {z v : ℂ}
local notation "Y" => Pieces.curve (domains (stable_succ hr)) j x
local notation "X" => Surface (stable_succ hr) Y
local notation "V" => Model (WP.dimension g (n + 1))
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains (stable_succ hr)) j)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "place" => Point X₀
local notation "coords" => FramedChart.coordinates (domains (stable_succ hr) j)
local notation "π₀" => pullback.fst pr (LocalChart.point coords x)
local notation "p" i:max => parametrization (stable_succ hr) (S.disk i)
local notation "r" i:max => Disk.r (Disk.small (System.disk S i))
local notation "H" i:max => Patch.familyPoint (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "Q" i:max => Patch.recover (S.patch i) (comparisons (stable_succ hr)) hx
  (dimension_succ (stable_succ hr)) (atlas (stable_succ hr)) (atlas (stable_succ (stable_succ hr)))
local notation "core" => (V × ℂ) × Model S.size
local notation "germ" => System.FamilyGerm (P := domains (stable_succ hr)) (j := j)

variable (I : Finset (Fin S.size)) (a : Fin S.size → Model (WP.dimension g (n + 1)) → ℂ)
local notation "F₀" => (V → X → place)

local notation "s₀" => sample S i
local notation "u₀" => Travels hx S Finset.univ

local notation "Z" y:max => Pieces.curve (domains (stable_succ hr)) j y
local notation "Y₁" y:max => Surface (stable_succ hr) (Z y)
local notation "A" y:max => above (hr := (stable_succ hr)) (j := j) (x := y)

local notation "G₀" y:max => sheet hr (Z y)

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections
open WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Retained Deligne.Retained.Valuation
open MarkDisk
local notation "ε" => actualMarkedOpenEvaluation

local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (base))
local notation "fr" => FramedChart.frames (domains h₊ j) 0
local notation "frame" y:max => fibreFrame (LocalChart.point coords y) fr
local notation "π" y:max => pullback.fst pr (LocalChart.point coords y)

set_option maxHeartbeats 550000 in
-- Identify the marked logarithmic frame on the cartesian fibre and the uniformized cover.
theorem disk_square (U : UniformizesCurves hr)
    {B : V × ℂ → place} {e : ℂ} {F L f : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (h₀ : F 0 = 0) (hD : deriv F 0 ≠ 0)
    (hL : AnalyticAt ℂ L 0) (hL' : deriv L 0 ≠ 0) (hL₀ : L 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, (A x) ((G₀ x) (L z)) = B (x, e + F z))
    (hf : AnalyticAt ℂ f 0) (hf₀ : f 0 = 0)
    (D : AtMark Y) (l : Retained.Chart Y 0) (b : ℂ → ℂ)
    (hz : b 0 = 0) (ha : AnalyticAt ℂ b 0)
    (hd : deriv b 0 * D.frameValue l (frame x) = 1)
    (he : ∀ᶠ z in 𝓝 0, D.D.point (b z) ≫ π x = B (x, e + f z)) :
    Drop.hyperbolicSquare hr U j x =
      1 / (4 * (‖deriv L 0‖ ^ 2 * ((‖deriv F 0‖ ^ 2)⁻¹ * ‖deriv f 0‖ ^ 2))) := by
  obtain ⟨w,hw,hw₀,hw',hu⟩ := inverse_parameter hF h₀ hD hf hf₀
  let a := L ∘ w
  let T := (centreLift hr Y).toSL2R
  have h₁ : AnalyticAt ℂ L (w 0) := hw₀.symm ▸ hL
  have hh : AnalyticAt ℂ a 0 := h₁.comp hw
  have h₂ : deriv a 0 = deriv L 0 * ((deriv F 0)⁻¹ * deriv f 0) := by
    unfold a
    rw [deriv_comp 0 h₁.differentiableAt hw.differentiableAt,hw₀,hw']
  have hc : a 0 = 0 := (congrArg L hw₀).trans hL₀
  have hh' : deriv a 0 ≠ 0 := h₂.trans_ne (mul_ne_zero hL'
    (mul_ne_zero (inv_ne_zero hD) (normalized_regular hr hf D l hz ha hd he)))
  have hb : NormalizedBranch hr (uniformizes hr) (F := Y) (frame x) (Beltrami.upper T ∘ a) := by
    obtain ⟨hk,hk'⟩ := Sphere.upper_analytic T
    rw [←hc] at hk
    refine ⟨hk.comp hh,?_,D,l,b,hz,ha,hd,?_⟩
    · rw [deriv_comp 0 hk.differentiableAt hh.differentiableAt,hc]
      exact mul_ne_zero hk' hh'
    have ht := hw.continuousAt.tendsto
    rw [hw₀] at ht
    have hm := ha.continuousAt.tendsto
    rw [hz] at hm
    filter_upwards [ht.eventually h,hu,he,hm.eventually (ball_mem_nhds _ D.D.pos)]
      with v hv hv' hb' hq
    refine ⟨diskLift T (a v),rfl,?_⟩
    rw [←forget_param hr Y]
    have hh : parametrization h₊ (C := Y) D.D (b v) = (G₀ x) (a v) := by
      apply above_inj (j := j) (x := x) (hr := h₊)
      rw [above,param_point h₊ D.D hq,hb',← hv']
      exact hv.symm
    rw [hh]
    exact (develop hr (uniformizes hr) (retainedCurve hr Y)).apply_symm_apply _
  rw [Drop.square_read, normalized_weight hr (F := Y) (uniformizes hr) U (frame x) hb
    (upper_branch T hc hh').1, Real.exp_log (by have := norm_pos_iff.mpr hh'; positivity)]
  rw [h₂, norm_mul, norm_mul, norm_inv, mul_pow, mul_pow, inv_pow]
  ring

end Surface.Variation
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
