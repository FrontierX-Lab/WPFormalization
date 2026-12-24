import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDirection

/-! Infinitesimal image and phase of a lifted horizontal vector. -/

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
variable {x : Model m} {z : ℂ} {a : Model m × ℂ → ℂ} {f g : Model m × ℂ → ℝ}
local notation "F" => Many.leafMove a
local notation "D" => fderiv ℝ (Many.leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : Model m × ℂ → ℂ}



variable (v : Model m)
local notation "Λ" f:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex f)

def horizontalVelocity (b : B → ℂ) (f : B → ℝ) (p : B) : ℂ :=
  rd (v, (Λ f) p) b p

theorem velocity_expansion {p : B} (hb : ∀ᶠ q in 𝓝 p, RegularMap b q) :
    horizontalVelocity v b f =ᶠ[𝓝 p] rd (hor v) b + (Λ f) * dz Z₄ b := by
  filter_upwards [hb] with q hq
  have he := (vertical_hol hq.1 hq.2.2.1).1
  change rd (v, (Λ f) q) b q = rd (hor v) b q + (Λ f) q * dz Z₄ b q
  rw [rd_pair_sum b J₄, ← rd_real_pair, he, mul_zero, add_zero]; rfl

theorem velocity_smooth {p : B} (hb : ∀ᶠ q in 𝓝 p, RegularMap b q)
    (hf : ContDiff ℝ ∞ f) : SmoothAt (horizontalVelocity v b f) p := by
  have hs := hb.self_of_nhds.1
  exact ((rd_smooth hs (hor v)).add
    ((lift_smooth (asComplex_smooth hf.contDiffAt) _ _).mul (dz_smooth hs Z₄)))
    |>.congr_of_eventuallyEq (velocity_expansion v hb)

theorem velocity_rate {p : B} (hb : ∀ᶠ q in 𝓝 p, RegularMap b q)
    (hf : ContDiff ℝ ∞ f) :
    dz Z₄ (horizontalVelocity v b f) p =
      rd (v, (Λ f) p) (dz Z₄ b) p + dz Z₄ (Λ f) p * dz Z₄ b p := by
  have hs := hb.self_of_nhds.1
  have hl := lift_smooth (asComplex_smooth (x := p) hf.contDiffAt) Z₄ (basePair J₄ v)
  have he : dz (Liouville.mirror Z₄) b =ᶠ[𝓝 p] 0 :=
    hb.mono fun _ hq => (vertical_hol hq.1 hq.2.2.1).1
  have h₀ : dz (Liouville.mirror Z₄) (dz Z₄ b) p = 0 := by
    rw [dz_comm _ _ hs, dz_congr he]
    simp [dz, rd]
  rw [dz_congr (velocity_expansion v hb), dz_add Z₄ (rd_smooth hs _)
    (show SmoothAt ((Λ f) * dz Z₄ b) p from hl.mul (dz_smooth hs Z₄)),
    dz_mul Z₄ hl (dz_smooth hs _),
    ← rd_dz _ _ hs, rd_pair_sum (dz Z₄ b) J₄ p v ((Λ f) p), ← rd_real_pair, h₀, mul_zero, add_zero]
  change rd (hor v) _ _ + _ = rd (hor v) _ _ + _ + _
  ring

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
