import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafFourResidual


/-! Laplacians of the weights of a disk partition cancel locally. -/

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

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families h₄)} {x y : Model d₄}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains h₄ i).coordinates.domain)
    [Smooth ((domains h₄).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget h₄) ((domains h₄).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

local notation "K" => prodJ (Hermitian.J d₄)


local notation "J₄" => Hermitian.J d₄

variable {ι : Type} [Fintype ι] (C : Plane.Cover ι) (F : ι → ℂ → ℝ)

open Plane

theorem zero_dd_outside (f : ℂ → ℝ) (w : ℂ) (hw : w ∉ tsupport f) : dd f w = 0 := by
  unfold dd
  rw [leaf_hessian_germ (notMem_tsupport_iff_eventuallyEq.mp hw)]
  have h (v : ℂ) : dir v (0 : ℂ → ℝ) = 0 := by ext w; simp [dir]
  rw [hessian, h (Radial.J Complex.I), h (Radial.J 1)]
  simp [dir]

theorem sum_dd (a : ι) (w : ℂ) (hw : w ∈ tsupport (C.weight a a)) :
    ∑ b, dd (C.weight a b) w = 0 := by
  unfold dd
  rw [← Relative.hessian_sum Radial.J (f := C.weight a)
    (fun b y => (C.smooth a b).differentiable (by simp) y)
    (fun b y v => (smooth_dir (C.smooth a b) v).differentiable (by simp) y),
    leaf_hessian_germ (C.unity a w hw)]
  have h (v : ℂ) : dir v (1 : ℂ → ℝ) = 0 := by ext w; simp [dir]
  rw [hessian, h (Radial.J Complex.I), h (Radial.J 1)]
  simp [dir]

theorem continuous_dd {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (dd f) := by
  unfold dd hessian
  exact continuous_const.mul (((smooth_dir (smooth_dir hf _) _).continuous).sub
    ((smooth_dir (smooth_dir hf _) _).continuous))

def sourceLaplacian (a b : ι) (w : ℂ) : ℝ := F a w * (C.weight a b w * dd (C.weight a a) w)

def targetLaplacian (a b : ι) (w : ℂ) : ℝ := F a w * (C.weight a a w * dd (C.weight a b) w)

theorem laplacian_terms (hi : ∀ a, IntegrableOn (F a) (tsupport (C.weight a a))) (a b : ι) :
    Integrable (sourceLaplacian C F a b) ∧ Integrable (targetLaplacian C F a b) := by
  have hc := C.compact a
  constructor
  · refine ((hi a).mul_continuousOn ((C.smooth a b).continuous.mul
      (continuous_dd (C.smooth a a))).continuousOn hc).integrable_of_forall_notMem_eq_zero ?_
    intro w hw
    simp [zero_dd_outside _ _ hw]
  refine ((hi a).mul_continuousOn ((C.smooth a a).continuous.mul
    (continuous_dd (C.smooth a b))).continuousOn hc).integrable_of_forall_notMem_eq_zero ?_
  intro w hw
  have h : C.weight a a w = 0 := (notMem_tsupport_iff_eventuallyEq.mp hw).self_of_nhds
  simp [h]

theorem laplacian_sums (a : ι) (w : ℂ) :
    (∑ b, sourceLaplacian C F a b w) = F a w * dd (C.weight a a) w ∧
      (∑ b, targetLaplacian C F a b w) = 0 := by
  by_cases hw : w ∈ tsupport (C.weight a a)
  · have he := (C.unity a w hw).self_of_nhds
    simp only [Finset.sum_apply, Pi.one_apply] at he
    simp only [sourceLaplacian, targetLaplacian, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_dd C a w hw, he, one_mul, mul_zero, and_self]
  have h : C.weight a a w = 0 := (notMem_tsupport_iff_eventuallyEq.mp hw).self_of_nhds
  simp [sourceLaplacian, targetLaplacian, h, zero_dd_outside _ _ hw]

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
