import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativePatchTangent

/-! The actual spin primitive is a fibre one-form off the marked points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff Real ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory Set Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop.Genus

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric Surface.Variation

variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₄" => stable_succ hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => markedMetric h₄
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
local notation "J₄" => Hermitian.J d₄
local notation "Z₄" => (ver (Model d₄) 1, ver (Model d₄) Complex.I)
local notation "K₄" => prodJ J₄
local notation "φ₄" => leafLog N₄ h₀ S k
local notation "w₄" => leafWeight N₄ h₀ S k
local notation "Λ" f:max u:max => Liouville.lift Z₄ (basePair J₄ u) (asComplex f)
local notation "Δ" => Liouville.mirror ((1, Complex.I) : ℂ × ℂ)

variable (l : Fin S.size)
local notation "χ₄" => S.familyCover R₄ h₀ D₄ (atlas h₄) (atlas h₅)
local notation "T₄" => Relative.Cover.change (χ₄) k l
local notation "F₄" => Relative.Change.F (T₄)
local notation "δ" => Relative.Change.coord (T₄)
local notation "φ₁" => leafLog N₄ h₀ S l
local notation "A₄" => area (asComplex φ₄)
local notation "A₁" => area (asComplex φ₁)

local notation "H" j:max => Patch.familyPoint (S.patch j) R₄ h₀ D₄ (atlas h₄) (atlas h₅)

theorem spin_patch_motion (hz : z ∈ (δ).source) {u : Model d₄}
    (hu : fderiv ℂ ((forget hr).onChart i) x u = 0) :
    (fderiv ℝ (F₄) (x,z) (u,fibreMotion hr hx (H k) u z)).2 =
      fibreMotion hr hx (H l) u ((δ) z) := by
  have hp : (H k) (x,z) = (H l) (x,(δ) z) := by
    have he := (S.family_position R₄ h₀ D₄ (atlas h₄) (atlas h₅) k l hz).self_of_nhds
    rw [Function.comp_apply,(T₄).fibre z hz] at he
    exact he.symm
  have hm := fibreMotion_change hr hx hu (genuine h₀ S k hz.1).self_of_nhds
    (genuine h₀ S l ((δ).map_source hz).1).self_of_nhds hp
  have he := (S.patch k).cross_near (S.patch l) R₄ h₀ D₄ (atlas h₄) (atlas h₅)
    (ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz.1))
    (ball_subset_closedBall (ball_subset_ball (S.disk l).small_lt.le ((δ).map_source hz).1))
    ((S.disk k).small.moves (S.disk l).small hz).2
  have hq : (S.patch l).recover R₄ h₀ D₄ (atlas h₄) (atlas h₅) ∘ (H k) =ᶠ[𝓝 (x,z)] (F₄) := he
  rw [← hq.fderiv_eq (𝕜 := ℝ),hm]

theorem spin_patch_pull (hz : z ∈ (δ).source)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) {u : Model d₄}
    (hu : fderiv ℂ ((forget hr).onChart i) x u = 0) (v : Model d₄) :
    spinPrimitive hr hx S k u v z = spinPrimitive hr hx S l u v ((δ) z) * deriv (δ) z := by
  have hd := spin_patch_density hr hx S k l hz ho u (fibreMotion hr hx (H k) u z)
  rw [spin_patch_motion hr hx S k l hz hu] at hd
  have ht := congrArg (conj : ℂ → ℂ) (spin_patch_tangent hr hx S k l hz ho v)
  rw [map_mul,map_mul,starRingEnd_self_apply] at ht
  have ha := (spin_leaf_regular hr hx S k hz.1 ho).2.density_cc
  have hb := (spin_leaf_regular hr hx S l ((δ).map_source hz).1
    (fibre_on_overlap h₀ S k l hz ho)).2.density_cc
  simp only [spinPrimitive,fibre_quadratic,map_mul,ha,hb]
  linear_combination -conj (tangent J₄ φ₄ v (x,z)) * hd +
    ((Λ φ₁ u) (x,(δ) z) - fibreMotion hr hx (H l) u ((δ) z)) * A₁ (x,(δ) z) * ht

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
