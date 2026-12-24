import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusTrace

/-! The third exterior power of the actual hyperbolic moving cotangent curvature.
The vertical pair is eliminated by the Pfaffian form of the Schur complement. -/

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
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ h₄
local notation "N₄" => (markedMetric h₄)
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄
variable {i : Index (families hr)}
    {x y : Model (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i x
local notation "Y'" => Pieces.curve (domains h₄) i y
local notation "coords" => FramedChart.coordinates (domains h₄ i)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h₄) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "oldMark" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
variable (hx : x ∈ (domains hr i).coordinates.domain)
    [Smooth ((domains hr).curve i x).prestable.projection]
    (S : Forget.Fibre.System (forget hr) ((domains hr).curve i x))
    (k : Fin S.size) {z : ℂ}
local notation "D" => System.patch S k
local notation "L" => Patch.sheet (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "H" => Patch.familyPoint (j := i) (x := x) (D) R₄ hx D₄ (atlas h₄) (atlas h₅)
local notation "G" p:max => Pieces.curve (domains h₅) (Patch.i (D)) ((L) p)

section
local notation "K" => prodJ (Hermitian.J d₄)

local notation "J₄" => Hermitian.J d₄
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
local notation "φ₄" => leafLog N₄ hx S k
local notation "w₄" => leafWeight N₄ hx S k


open Puncture

section Algebra

variable {E T : Type}

/-- Normalized coefficient of the square of a two-form on four vectors. -/
def pfFour (W : E → E → ℝ) (u v w t : E) :=
  W u v * W w t - W u w * W v t + W u t * W v w

/-- Normalized coefficient of the cube on six ordered vectors, expanded along the first. -/
def pfSix (W : E → E → ℝ) (u v w t a b : E) :=
  W u v * pfFour W w t a b - W u w * pfFour W v t a b +
    W u t * pfFour W v w a b - W u a * pfFour W v w t b + W u b * pfFour W v w t a

private theorem schur (W : E → E → ℝ) (u v w t a b : E) :
    W a b * pfSix W u v w t a b =
      pfFour W u v a b * pfFour W w t a b - pfFour W u w a b * pfFour W v t a b +
        pfFour W u t a b * pfFour W v w a b := by
  unfold pfSix pfFour
  ring

private theorem scaled_schur (W : E → E → ℝ) (F : T → E) (R : T → T → ℝ)
    (a b : E) (r : ℝ) (hr : 0 < r)
    (hv : π * W a b = r) (hs : ∀ u v, π ^ 2 * pfFour W (F u) (F v) a b = -r * R u v)
    (u v w t : T) :
    π ^ 3 * pfSix W (F u) (F v) (F w) (F t) a b = r * pfFour R u v w t := by
  apply mul_left_cancel₀ hr.ne'
  calc
    _ = π ^ 4 * (W a b * pfSix W (F u) (F v) (F w) (F t) a b) := by rw [← hv]; ring
    _ = (π ^ 2 * pfFour W (F u) (F v) a b) * (π ^ 2 * pfFour W (F w) (F t) a b) -
        (π ^ 2 * pfFour W (F u) (F w) a b) * (π ^ 2 * pfFour W (F v) (F t) a b) +
        (π ^ 2 * pfFour W (F u) (F t) a b) * (π ^ 2 * pfFour W (F v) (F w) a b) := by
      rw [schur]
      ring
    _ = _ := by simp only [hs]; unfold pfFour; ring

end Algebra

local notation "W₆" => (fun u v : B => hessian K w₄ u v (x,z))
local notation "R₆" => (fun u v : Model d₄ => residual J₄ φ₄ u v (x,z))

private theorem vertical_coefficient (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) :
    π * (W₆) A₄ B₄ = Real.exp (φ₄ (x,z)) := by
  have hd := ball_subset_closedBall (ball_subset_ball (S.disk k).small_lt.le hz)
  have he : ∀ᶠ p in 𝓝 (x,z), offSection hx S k p :=
    eventually_all.mpr fun t => S.avoids_mark R₄ hx D₄ (atlas h₄) (atlas h₅) k hd t (ho t)
  have hs := he.eventually_nhds.mp (leaf_regular_near N₄ U₄ hx S k
    (fun _ _ _ => rfl) hz)
  obtain ⟨f,hf,hg⟩ := extend_germ (hs.mono fun _ h => h.1)
  have hc : asComplex f =ᶠ[𝓝 (x,z)] asComplex φ₄ := hg.fun_comp Complex.ofReal
  have hq : Equation Z₄ (asComplex f) (x,z) := by
    refine ⟨Eventually.of_forall fun _ => asComplex_smooth hf.contDiffAt,
      Eventually.of_forall (fun _ => Complex.conj_ofReal _), ?_⟩
    filter_upwards [hs.self_of_nhds.2.2.2, mixed_germ hc Z₄ Z₄, hc] with p hp ht hp'
    rw [ht, hp, Liouville.area, Liouville.area, hp']
  have ha : (K) A₄ = B₄ := Prod.ext (map_zero J₄) (mul_one _)
  have hb : (K) B₄ = -A₄ := Prod.ext ((map_zero J₄).trans neg_zero.symm) Complex.I_mul_I
  have hh := hessian_rotate K hf A₄ A₄ (x := (x,z)) (by rw [ha,hb])
  have hj : pair K A₄ = Z₄ := Prod.ext rfl ha
  rw [ha,hj,hq.2.2.self_of_nhds,area_ofReal,Complex.ofReal_re,hg.self_of_nhds] at hh
  dsimp only
  rw [fibre_hessian hx S k hz ho,← leaf_hessian_germ hg,hh]
  field_simp

private theorem plane_coefficient (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v : Model d₄) :
    π ^ 2 * pfFour W₆ (hor u) (hor v) A₄ B₄ = -Real.exp (φ₄ (x,z)) * (R₆) u v := by
  have he := fibre_differential hx S k hz ho u v
  have hm := fibre_mass_formula hx S k hz ho u v
  unfold pfFour
  unfold Plane.dd Relative.restrict at hm
  unfold twoTwo Relative.restrict at he
  linear_combination he / 4 + hm / 4

/-- Pointwise cubic coefficient in the actual hyperbolic metric on the moving section. -/
theorem fibre_cubic (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (ho : ∀ t, (S.disk k).point z ≠ (Y).prestable.marks t) (u v w t : Model d₄) :
    π ^ 3 * pfSix W₆ (hor u) (hor v) (hor w) (hor t) A₄ B₄ =
      Real.exp (φ₄ (x,z)) * pfFour R₆ u v w t :=
  scaled_schur W₆ hor R₆ A₄ B₄ _ (Real.exp_pos _)
    (vertical_coefficient hx S k hz ho) (plane_coefficient hx S k hz ho) u v w t

end
end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
