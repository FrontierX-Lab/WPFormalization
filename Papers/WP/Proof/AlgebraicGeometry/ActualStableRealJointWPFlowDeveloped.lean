import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPhase

/-! Only the horizontal velocity and its derivative enter the actual marked field. -/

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

open Physical.Holonomy Physical.Holonomy.Goldman
open scoped Matrix.Norms.Elementwise

theorem developed_velocity (hf : ContDiff ℝ ∞ f) (hb : ∀ᶠ q in 𝓝 (x, z), RegularMap b q) :
    Jet (developedPath J₄ f b x id v z)
      (frameVelocity (b (x, z)) (horizontalVelocity v b f (x, z))
        ((dz Z₄ (horizontalVelocity v b f) (x, z) / dz Z₄ b (x, z)).im / 2)) := by
  let u := (v, (Λ f) (x, z))
  let γ := fun t : ℝ => (x + t • v, z + t • (Λ f) (x, z))
  have hγ : HasDerivAt γ u 0 := by
    simpa [γ, u] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x).prodMk
      (((hasDerivAt_id' (0 : ℝ)).smul_const ((Λ f) (x, z))).const_add z)
  have h₀ : γ 0 = (x, z) := by simp [γ]
  have hh := hb.self_of_nhds
  have hr : dz Z₄ b (x, z) ≠ 0 :=
    (vertical_hol hh.1 hh.2.2.1).2.trans_ne hh.2.2.2
  have hu : HasDerivAt (b ∘ γ) (horizontalVelocity v b f (x, z)) 0 := by
    have hq : DifferentiableAt ℝ b (γ 0) := h₀.symm ▸ hh.1.differentiableAt (by simp)
    have ht := hq.hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [h₀] at ht; exact ht
  have hd : HasDerivAt (dz Z₄ b ∘ γ) (rd u (dz Z₄ b) (x, z)) 0 := by
    have hq : DifferentiableAt ℝ (dz Z₄ b) (γ 0) := by
      rw [h₀]; exact (dz_smooth hh.1 Z₄).differentiableAt (by simp)
    have ht := hq.hasFDerivAt.comp_hasDerivAt 0 hγ
    rw [h₀] at ht; exact ht
  have he := phase_frame (dz Z₄ (Λ f) (x, z)).im
    (show 0 < ((b ∘ γ) 0).im by rw [Function.comp_apply, h₀]; exact hh.2.1)
    (show (dz Z₄ b ∘ γ) 0 ≠ 0 by rw [Function.comp_apply, h₀]; exact hr) hu hd
  rw [show (b ∘ γ) 0 = b (x, z) by rw [Function.comp_apply, h₀],
    show (dz Z₄ b ∘ γ) 0 = dz Z₄ b (x, z) by rw [Function.comp_apply, h₀]] at he
  rw [velocity_rate v hb hf, add_div, mul_div_cancel_right₀ _ hr, Complex.add_im]
  exact he

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
