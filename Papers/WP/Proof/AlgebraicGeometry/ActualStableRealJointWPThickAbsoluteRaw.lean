import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickUniform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickUniformEntropy

/-! Domination of the actual fibre-potential integrand. -/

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
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville

open Surface
variable (U : UniformizesCurves hr)


local notation "Q" => source hr


open WP.Geometry.Prestable WP.Geometry.SectionConormal Tail
local notation "k₀" => Spec (CommRingCat.of ℂ)
local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)
variable {h : 2 < 2 * 0 + n} (V₀ : UniformizesCurves h)
    (C : StableMarkedCurveFamily k₀ 0 3) [Smooth C.prestable.projection]
    (s : unit k₀ ≅ markedCotangent C 0) (M : SourceMetric h)

local notation "Q₀" => source h
local notation "I₀" => Index (families (stable_succ h))
local notation "d₊" => WP.dimension 0 (n + 1)

open Sphere Metric WP.Geometry.ComponentStability
open scoped Manifold

variable (R : StableMarkedCurveFamily k₀ 0 n) [Smooth R.prestable.projection]


open Filling WP.V5.Local.BorderedWP WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
local notation "U₃" => genusZero_uniformizes h₃
local notation "Δ₀" => linearGroup (markedImage (Classical.choose ((U₃) C)))
local notation "J₃" => develop h₃ (U₃) C
local notation "L₀" => loc h₃ C false

theorem raw_le {w v u a K : ℝ} (hw : 0 ≤ w) (ha : 0 ≤ a) (hu : v ≠ 0 → |u| ≤ K) :
    ‖w * (u * (v + a / π))‖ ≤
      K * (w * ‖v‖) + (w * (|u| * a)) / π := by
  have h : |u| * |v| ≤ K * |v| := by
    by_cases hv : v = 0
    · simp [hv]
    exact mul_le_mul_of_nonneg_right (hu hv) (abs_nonneg _)
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hw,abs_mul,Real.norm_eq_abs]
  calc
    _ ≤ w * (|u| * (|v| + |a / π|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)) hw
    _ = w * (|u| * |v|) + (w * (|u| * a)) / π := by
      rw [abs_of_nonneg (div_nonneg ha Real.pi_pos.le)]
      ring
    _ ≤ w * (K * |v|) + (w * (|u| * a)) / π :=
      add_le_add_left (mul_le_mul_of_nonneg_left h hw) _
    _ = _ := by ring

theorem absolute_sum {α : Type} [Fintype α] (g v e : α → ℂ → ℝ)
    (K : ℝ) (hg : ∀ k, Integrable (g k)) (hv : ∀ k, Integrable (v k))
    (he : ∀ k, Integrable (e k))
    (h : ∀ k, ∀ᵐ z, ‖g k z‖ ≤ K * v k z + e k z / π) :
    ‖∑ k, ∫ z, g k z‖ ≤
      K * (∑ k, ∫ z, v k z) + (∑ k, ∫ z, e k z) / π := by
  rw [Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  have hv' := (hv k).const_mul K
  have he' := (he k).div_const π
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae (hg k).norm (hv'.add he') (h k)).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add hv' he',integral_const_mul,integral_div]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
