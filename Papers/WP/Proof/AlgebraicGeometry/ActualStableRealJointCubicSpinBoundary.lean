import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusTrace

/-! Pass the punctured-disc Stokes limit to the actual vertical fibre pairing. -/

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

theorem spin_smooth {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r) (hn : z ≠ 0) :
    Liouville.SmoothAt (spinPrimitive hr hx S k u v) z := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have ho := fun t (ht : (S.disk k).point z = (Y).prestable.marks t) => hn ((S.patch k).isolated z
    hd t ht)
  have he : ∀ᶠ p in 𝓝 (x, z), offSection h₀ S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ h₀ D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have h := ((leaf_regular_near N₄ U₄ h₀ S k
    (fun _ _ _ => rfl) hz).self_of_nhds he).2
  have hs : SmoothAt (fun w => Liouville.lift Z₄ (basePair J₄ u)
      (asComplex φ₄) (x, w)) z :=
    (lift_smooth h.smooth Z₄ (basePair J₄ u)).comp z (contDiffAt_const.prodMk contDiffAt_id)
  exact (hs.sub ((spin_motion_analytic hr hx S k hu hz).contDiffAt.restrict_scalars ℝ)).mul
    ((fibre_quadratic_analytic h₀ S k v hz hn).contDiffAt.restrict_scalars ℝ)

theorem spin_integrable {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    Integrable (fun z => S.weight k k z * (dz Δ (spinPrimitive hr hx S k u v) z).im) := by
  have h := (fibre_integrable_trace h₀ S k u v).congr (spin_trace_ae hr hx S k hu v)
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by norm_num : (-4 : ℝ) ≠ 0)) _).mp
  exact h

theorem spin_boundary {u : Model d₄} (hu : fderiv ℂ ((forget hr).onChart i) x u = 0)
    (v : Model d₄) :
    Tendsto (fun j => ∫ z, (dz Δ (asComplex (Puncture.shield (S.weight k k) j)) z *
      spinPrimitive hr hx S k u v z).im) atTop
        (𝓝 (-(∫ z, S.weight k k z * (dz Δ (spinPrimitive hr hx S k u v) z).im))) :=
  Puncture.spin_shield_limit ⟨S.weight_smooth k k,S.weight_compact k⟩
    (fun _ hz hn => spin_smooth hr hx S k hu v (S.weight_inner k hz) hn)
    (spin_integrable hr hx S k hu v)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
