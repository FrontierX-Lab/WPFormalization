import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVerticalMain
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinBoundary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinStokes

/-! Stokes for each genuine fibre disc and reduction of the vertical WP integral to one residue. -/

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

theorem spin_chart_stokes {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    Integrable (fun z => (dz Δ (asComplex (S.weight k k)) z *
      spinPrimitive hr hx S k u v z).im) ∧
      (∫ z, S.weight k k z * (dz Δ (spinPrimitive hr hx S k u v) z).im) =
        -(∫ z, (dz Δ (asComplex (S.weight k k)) z * spinPrimitive hr hx S k u v z).im) -
          π * (S.weight k k 0 * (spinChartResidue hr hx S k u v).im) :=
  Puncture.spin_stokes ⟨S.weight_smooth k k,S.weight_compact k⟩
    (fun _ hz hn => spin_smooth hr hx S k hu v (S.weight_inner k hz) hn)
    (spin_integrable hr hx S k hu v) _ (spin_chart_mass hr hx S k hu v)

theorem spin_trace_residue {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    nativeTrace h₀ S u v =
      4 * (∑ j, ∫ z, (dz Δ (asComplex (S.weight j j)) z * spinPrimitive hr hx S j u v z).im) +
        4 * π * (spinChartResidue hr hx S (spinMain hr S) u v).im := by
  rw [spin_native hr hx S hu v]
  simp_rw [fun j => (spin_chart_stokes hr hx S j hu v).2]
  rw [Finset.sum_sub_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,
    spin_residue_sum hr hx S u v]
  ring

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
