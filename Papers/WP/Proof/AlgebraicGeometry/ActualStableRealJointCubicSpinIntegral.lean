import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeTrace

/-! Identify the WP trace integral of a vertical variation with the antiholomorphic derivative. -/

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

attribute [local instance] finiteType
open scoped Real ComplexConjugate
open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g (n + 1)
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families (stable_succ hr))}
    {x : Model (WP.dimension g (n + 1))}
    (hx : x ∈ (source hr i).coordinates.domain)
    [Smooth ((domains (stable_succ hr)).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget (stable_succ hr))
      ((domains (stable_succ hr)).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "h₀" => spin_domain hr hx
local notation "D" => System.patch S k
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

theorem spin_trace {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hn : z ≠ 0) :
    traceWedge (deformation J₄ φ₄ u (x, z)) (deformation J₄ φ₄ v (x, z)) =
      -4 * (dz Δ (spinPrimitive hr hx S k u v) z).im := by
  rw [spin_dbar hr hx S k hu v hz hn,deformation,deformation,beltrami,beltrami,
    trace_beta,fibre_quadratic,area_ofReal,map_mul,Complex.conj_ofReal]
  rw [mul_left_comm (tangent J₄ φ₄ u (x, z))]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  unfold tangent
  ring

theorem spin_trace_ae {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    (fun z => S.weight k k z * traceWedge (deformation J₄ φ₄ u (x, z))
      (deformation J₄ φ₄ v (x, z))) =ᵐ[volume]
    (fun z => -4 * (S.weight k k z * (dz Δ (spinPrimitive hr hx S k u v) z).im)) := by
  have hn : ∀ᵐ z : ℂ, z ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with z hz
  by_cases h : S.weight k k z = 0
  · rw [h,zero_mul,zero_mul,mul_zero]
  rw [spin_trace hr hx S k hu v (S.weight_inner k (subset_tsupport _ h)) hz,mul_left_comm]

theorem spin_native {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    nativeTrace h₀ S u v = -4 * ∑ j, ∫ z, S.weight j j z *
      (dz Δ (spinPrimitive hr hx S j u v) z).im := by
  rw [nativeTrace,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_congr_ae (spin_trace_ae hr hx S j hu v),integral_const_mul]

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
