import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRelativeAction

/-! Value estimates imply positivity and moderate growth for a scalar with all boundary labels. -/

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
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


def StrictCap (f : V → ℝ) (x : V) : Prop :=
  ∀ v, v ≠ 0 → ∃ a b : ℝ, 0 < b ∧ ∀ᶠ t in 𝓝 (0 : ℝ),
    f (ray x v t) + f (ray x (J₀ v) t) ≤ 2 * f x + a * t - b * t ^ 2

theorem negative_second {f : ℝ → ℝ} (h : ContDiffAt ℝ ∞ f 0) :
    deriv (deriv (-f)) 0 = -deriv (deriv f) 0 := by
  have he : deriv (-f) =ᶠ[𝓝 0] -deriv f := by
    filter_upwards [(h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with t ht
    exact (ht.differentiableAt one_ne_zero).hasDerivAt.neg.deriv
  rw [he.deriv_eq]
  exact ((h.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)).hasDerivAt.neg.deriv

theorem positive_of_cap (hx : x ∈ smoothOpen hr i) (h : StrictCap (N.value i) x) :
    N.Positive i x := by
  intro v hv
  obtain ⟨a,b,hb,he⟩ := h v hv
  let F := N.value i ∘ ray x v
  let G := N.value i ∘ ray x (J₀ v)
  have hl : Lower (-F + -G) (-a) (-b) := by
    filter_upwards [he] with t ht
    simp only [F,G,Pi.add_apply,Pi.neg_apply,Function.comp_apply,ray_zero]
    linarith only [ht]
  have hf : ContDiffAt ℝ ∞ F 0 := ray_smooth (N.smooth i x hx) _
  have hg : ContDiffAt ℝ ∞ G 0 := ray_smooth (N.smooth i x hx) _
  have ht := (pair_lower (F := -F) (G := -G) hf.neg hg.neg hl).2
  rw [negative_second hf,negative_second hg] at ht
  rw [levi_line hx,neg_mul,← mul_neg]
  apply mul_pos (by positivity)
  change 0 < -(deriv (deriv F) 0 + deriv (deriv G) 0)
  linarith only [ht,hb]

def ModerateValues (hr : 2 < 2 * g + n) (i : Index (families hr)) (p : V)
    (f : V → ℝ) : Prop :=
  ∀ E : Poincare.Coordinates (smoothOpen hr i) p,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, y ∈ smoothOpen hr i →
      ∀ v, Paired f y (E.frame y v) (B * ‖v‖) (B * ‖v‖ ^ 2)

theorem controlled_of_values {p : V}
    (hp : ∀ y ∈ smoothOpen hr i, N.Positive i y)
    (hs : ModerateValues hr i p (N.value i)) : N.Controlled i p := by
  intro E
  obtain ⟨B,hB,he⟩ := hs E
  refine ⟨(4 * π)⁻¹ * (2 * B),by positivity,?_⟩
  filter_upwards [he] with z hz
  intro hu
  have hb (v) := paired_point (N := N) hu hB (norm_nonneg v) (u := E.frame z v) (hz hu v)
  exact ⟨fun v => (hb v).1,levi_bound hu (hp z hu) (A := E.frame z) (fun v => (hb v).2)⟩


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
