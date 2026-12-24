import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiscAxes

/-! Poincaré growth follows from bounded oscillations on finitely many complex discs. -/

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


local notation "Slots" => Fin (2 * WP.dimension g n)

def AxisDiscs (hr : 2 < 2 * g + n) (i : Index (families hr)) (p : V)
    (f : V → ℝ) : Prop :=
  ∀ E : Poincare.Coordinates (smoothOpen hr i) p,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, y ∈ smoothOpen hr i →
      ∀ k : Slots, ThroughDisc f y (E.frame y (unitVector k)) B

theorem disc_congr {f q : V → ℝ} {u : V} {B : ℝ} (he : f =ᶠ[𝓝 x] q)
    (h : ThroughDisc f x u B) : ThroughDisc q x u B := by
  obtain ⟨F,hs,hx,hd,h₁,h₂⟩ := h
  have ht (ξ : ℂ) (ho : DiscOscillation (f ∘ diameter F ξ) B) :
      DiscOscillation (q ∘ diameter F ξ) B := by
    obtain ⟨G,hg,hb,hm⟩ := ho
    have hc := (diameter_smooth hs ξ).continuousAt.tendsto
    rw [diameter_zero,hx,ContinuousLinearEquiv.symm_apply_apply] at hc
    have hq := hc.eventually he
    refine ⟨G,hg,hb,?_⟩
    filter_upwards [hm,hq] with t hu ht'
    simp only [Function.comp_apply] at hu ⊢
    rwa [← ht',← hq.self_of_nhds]
  exact ⟨F,hs,hx,hd,ht 1 h₁,ht Complex.I h₂⟩

theorem controlled_discs {p : V} (hpos : ∀ y ∈ smoothOpen hr i, N.Positive i y)
    (hd : AxisDiscs hr i p (N.value i)) : N.Controlled i p := by
  intro E
  obtain ⟨B,hB,he⟩ := hd E
  let a : ℝ := (2 * d₀ : ℕ) * discBound B
  have ha : 0 ≤ a := mul_nonneg (by positivity) (disc_bound_nonneg hB)
  refine ⟨max a ((2 * d₀ : ℕ) * a),ha.trans (le_max_left _ _),?_⟩
  filter_upwards [he] with z hz
  intro hu
  have hk (k : Slots) := disc_point (N := N) hu hB (hz hu k)
  constructor
  · intro v
    have hh := coordinate_bound (slopeMap (E.frame z) N i z) (B := discBound B)
      (fun k => (hk k).1) v
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  intro v w
  have hh := matrix_bound hu (hpos z hu) (E.frame z) (B := discBound B)
    (fun k => (hk k).2) v w
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
