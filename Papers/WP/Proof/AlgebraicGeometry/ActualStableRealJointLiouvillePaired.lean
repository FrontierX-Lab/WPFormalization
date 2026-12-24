import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleBarrier

/-! Bounds from a paired lower support retain the cancellation of pure holomorphic terms. -/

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


variable {F G : ℝ → ℝ} {a b : ℝ}

theorem pair_lower (hf : ContDiffAt ℝ ∞ F 0) (hg : ContDiffAt ℝ ∞ G 0)
    (hl : Lower (F + G) a b) :
    deriv F 0 + deriv G 0 = a ∧ -(deriv (deriv F) 0 + deriv (deriv G) 0) ≤ 2 * b := by
  have he : deriv (F + G) =ᶠ[𝓝 0] deriv F + deriv G := by
    filter_upwards [(hf.of_le (show 1 ≤ ∞ by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with t ht hu
    exact ((ht.differentiableAt (by simp)).hasDerivAt.add
      (hu.differentiableAt (by simp)).hasDerivAt).deriv
  have he' := ((hf.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)).hasDerivAt.add ((hg.derivWithin
      (show ∞ + 1 ≤ ∞ by simp)).differentiableAt (by simp)).hasDerivAt
  have ht := lower_jet (F := F + G) (hf.add hg) hl
  rw [he.self_of_nhds,he.deriv_eq,he'.deriv] at ht
  exact ht

theorem ray_smooth {f : V → ℝ} (h : ContDiffAt ℝ ∞ f x) (u : V) :
    ContDiffAt ℝ ∞ (f ∘ ray x u) 0 := by
  have hh : ContDiffAt ℝ ∞ f (ray x u 0) := by rwa [ray_zero]
  exact hh.comp 0 (by unfold ray; fun_prop)

def Paired (f : V → ℝ) (x u : V) (r s : ℝ) : Prop :=
  (∃ a, ‖a‖ ≤ r ∧ Lower (f ∘ ray x u + f ∘ ray x (J₀ u)) a s) ∧
    ∃ b, ‖b‖ ≤ r ∧ Lower (f ∘ ray x (-u) + f ∘ ray x (J₀ u)) b s

theorem paired_jet {f : V → ℝ} {u : V} {r s : ℝ} (h : ContDiffAt ℝ ∞ f x)
    (hp : Paired f x u r s) :
    ‖deriv (f ∘ ray x (J₀ u)) 0‖ ≤ r ∧
      -(deriv (deriv (f ∘ ray x u)) 0 + deriv (deriv (f ∘ ray x (J₀ u))) 0) ≤ 2*s := by
  obtain ⟨⟨a,ha,hl⟩,b,hb,hm⟩ := hp
  obtain ⟨he,ht⟩ := pair_lower (ray_smooth h u) (ray_smooth h (J₀ u)) hl
  have he' := (pair_lower (ray_smooth h (-u)) (ray_smooth h (J₀ u)) hm).1
  have hn : deriv (f ∘ ray x (-u)) 0 = -deriv (f ∘ ray x u) 0 := by
    simp only [line_first (h.differentiableAt (by simp)),dir,map_neg]
  rw [hn] at he'
  refine ⟨?_,ht⟩
  rw [Real.norm_eq_abs,abs_le] at ha hb ⊢
  constructor <;> linarith

theorem paired_point (hx : x ∈ smoothOpen hr i) {u : V} {B t : ℝ}
    (hb : 0 ≤ B) (ht : 0 ≤ t) (hp : Paired (N.value i) x u (B * t) (B * t ^ 2)) :
    ‖N.slope i x u‖ ≤ ((4 * π)⁻¹ * (2 * B)) * t ∧
      N.levi i x u (J₀ u) ≤ ((4 * π)⁻¹ * (2 * B)) * t ^ 2 := by
  obtain ⟨h₁,h₂⟩ := paired_jet (N.smooth i x hx) hp
  have hc : 0 ≤ (4 * π)⁻¹ := by positivity
  constructor
  · rw [slope_line hx,norm_mul,Real.norm_of_nonneg hc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁.trans
      (mul_le_mul_of_nonneg_right (by linarith) ht)) hc
  rw [levi_line hx,neg_mul,← mul_neg,mul_assoc, mul_assoc 2]
  exact mul_le_mul_of_nonneg_left h₂ hc


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
