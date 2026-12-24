import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereRebasedDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafBetaGrowth


/-! An estimate for the marked derivative before applying the upper half-plane frame. -/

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
local notation "J₄" => Hermitian.J d₄
local notation "K" => prodJ (Hermitian.J d₄)
local notation "A₄" => ver (Model d₄) 1
local notation "B₄" => ver (Model d₄) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model d₄} {z : ℂ} {a : B → ℂ} {f g : B → ℝ}
local notation "F" => leafMove a
local notation "D" => fderiv ℝ (leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Reflection
open scoped Matrix.Norms.Elementwise ComplexConjugate

variable {b : B → ℂ} {t : ℂ → ℂ}

theorem regular_diagonal (hb : ∀ᶠ p in 𝓝 (x, z), RegularMap b p) (u : Model d₄) :
    traceWedge (deformation J₄ (poincareLog b) u (x, z))
      (deformation J₄ (poincareLog b) (J₄ u) (x, z)) =
      4 * Real.exp (poincareLog b (x, z)) *
        Complex.normSq (tangent J₄ (poincareLog b) u (x, z)) := by
  obtain ⟨m, hm, _, hg⟩ := map_extension hb
  have hc : asComplex m =ᶠ[𝓝 (x, z)] asComplex (poincareLog b) := hg.fun_comp Complex.ofReal
  have ht (a) : tangent J₄ (poincareLog b) a (x, z) = tangent J₄ m a (x, z) :=
    (mu_germ hc Z₄ (basePair J₄ a)).self_of_nhds.symm
  rw [deformation, deformation, beltrami, beltrami, trace_beta]
  change _ * (tangent J₄ (poincareLog b) u (x, z) *
    conj (tangent J₄ (poincareLog b) (J₄ u) (x, z))).im = _
  rw [ht, ht, tangent_rotate Relative.complex_square hm, map_mul, Complex.conj_I,
    mul_left_comm _ (-Complex.I), Complex.mul_conj]
  simp

theorem regular_size (ht : AnalyticAt ℂ t z)
    (hb : ∀ᶠ p in 𝓝 (x, t z), RegularMap b p) (u : Model d₄) (w : ℂ) :
    ‖deformation J₄ (poincareLog b) u (x, t z) (fderiv ℝ t z w)‖ ^ 2 ≤
      traceWedge (fderiv ℝ (markedCurrent J₄ b x u ∘ t) z)
        (fderiv ℝ (markedCurrent J₄ b x (J₄ u) ∘ t) z) * ‖w‖ ^ 2 := by
  obtain ⟨_, hh⟩ := marked_current J₄ hb
  rw [trace_affine_comp ht ((hh u).2.1.differentiableAt (by simp))
    ((hh (J₄ u)).2.1.differentiableAt (by simp)), marked_wedge J₄ hb, regular_diagonal hb,
    ht.differentiableAt.fderiv_restrictScalars ℝ, Plane.determinant]
  refine (beta_growth _ (tangent J₄ (poincareLog b) u (x, t z)) (fderiv ℂ t z w)).trans ?_
  have he : fderiv ℂ t z w = w * fderiv ℂ t z 1 := by
    simp
  rw [he, norm_mul, mul_pow]
  simp only [Complex.normSq_eq_norm_sq]
  exact le_of_eq (by ring)


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
