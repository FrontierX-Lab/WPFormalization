import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiscControl

/-! Testing a polarized potential on the distinguished boundary of the unit bidisc. -/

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


open scoped ComplexConjugate
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Closed" => Metric.closedBall (0:ℂ) 1
local notation "Circle" => Metric.sphere (0:ℂ) 1

def PolarizedDisc (f : V → ℝ) (F : ℂ → Model d₀) (B : ℝ) : Prop :=
  ∃ G : ℂ × ℂ → ℂ, DifferentiableOn ℂ G (Closed ×ˢ Closed) ∧
    (∀ p ∈ Circle ×ˢ Circle, ‖G p - G 0‖ ≤ B) ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), f ((c₀).symm (F z)) = (G (z,conj z)).re

theorem polar_oscillation {f : V → ℝ} {F : ℂ → Model d₀}
    {B : ℝ} (h : PolarizedDisc f F B) {ξ : ℂ} (hξ : ‖ξ‖ = 1) :
    DiscOscillation (f ∘ diameter F ξ) B := by
  obtain ⟨G,hg,hb,he⟩ := h
  let r := fun t : ℂ => (t * ξ,t * conj ξ)
  have hr : MapsTo r Closed (Closed ×ˢ Closed) := by
    intro t ht
    simp only [Metric.mem_closedBall,dist_zero_right] at ht
    simp [r,Metric.mem_closedBall,hξ,ht]
  have hs : MapsTo r Circle (Circle ×ˢ Circle) := by
    intro t ht
    simp only [Metric.mem_sphere,dist_zero_right] at ht
    simp [r,hξ,ht]
  have hh : DifferentiableOn ℂ r Closed := by unfold r; fun_prop
  refine ⟨fun t => G (r t) - G 0,
    ((hg.comp hh hr).diffContOnCl_ball (Subset.rfl)).sub_const _,
    fun t ht => hb _ (hs ht),?_⟩
  have ht : Tendsto (fun t : ℝ => (t:ℂ) * ξ) (𝓝 0) (𝓝 0) := by
    have hv : Continuous (fun t : ℝ => (t:ℂ) * ξ) := Complex.continuous_ofReal.mul continuous_const
    simpa only [Complex.ofReal_zero,zero_mul] using hv.tendsto (0:ℝ)
  have h₀ : f ((c₀).symm (F 0)) = (G 0).re := by
    have hh' := he.self_of_nhds
    rw [map_zero] at hh'
    exact hh'
  filter_upwards [ht.eventually he] with t ht'
  rw [Function.comp_apply,Function.comp_apply,diameter_zero,h₀,diameter,ht',map_mul,
    Complex.conj_ofReal,Complex.sub_re]

def PolarizedBoundary (hr : 2 < 2 * g + n) (i : Index (families hr)) (p : V)
    (f : V → ℝ) : Prop :=
  ∀ E : Poincare.Coordinates (smoothOpen hr i) p,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, y ∈ smoothOpen hr i →
      ∀ k : Slots, ∃ F : ℂ → Model d₀,
        ContDiffAt ℂ ∞ F 0 ∧ F 0 = c₀ y ∧ deriv F 0 = c₀ (E.frame y (unitVector k)) ∧
          PolarizedDisc f F B

theorem controlled_polar {p : V} (hpos : ∀ y ∈ smoothOpen hr i, N.Positive i y)
    (hd : PolarizedBoundary hr i p (N.value i)) : N.Controlled i p := by
  apply controlled_discs hpos
  intro E
  obtain ⟨B,hB,he⟩ := hd E
  refine ⟨B,hB,?_⟩
  filter_upwards [he] with z hz
  intro hu k
  obtain ⟨F,hf,h₀,h₁,hq⟩ := hz hu k
  exact ⟨F,hf,h₀,h₁,polar_oscillation hq (norm_one),polar_oscillation hq Complex.norm_I⟩


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
