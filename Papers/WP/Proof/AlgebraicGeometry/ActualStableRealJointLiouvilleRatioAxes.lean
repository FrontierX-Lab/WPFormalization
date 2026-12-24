import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleSizeJet

/-! Control both Chern derivatives along actual axes by normalized squared frame sizes. -/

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

def RatioAxes (hr : 2 < 2 * g + n) (i : Index (families hr)) (p : V)
    (f : V → ℝ) (r : Fin n → V → ℝ) : Prop :=
  ∀ E : Poincare.Coordinates (smoothOpen hr i) p,
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, y ∈ smoothOpen hr i →
      ∀ k : Slots, ∃ F : ℂ → Model d₀, ContDiffAt ℂ ∞ F 0 ∧ F 0 = c₀ y ∧
        deriv F 0 = c₀ (E.frame y (unitVector k)) ∧
          ∀ ξ ∈ ({1,Complex.I} : Set ℂ),
            RatioDisc (f ∘ diameter F ξ) B ∧ ∀ j, RatioDisc (r j ∘ diameter F ξ) B

theorem jet_congr {f q : ℝ → ℝ} {B : ℝ} (h : JetBound f B) (he : q =ᶠ[𝓝 0] f) :
    JetBound q B := by
  obtain ⟨d,e,hd,he',h₁,h₂⟩ := h
  refine ⟨d,e,?_,he',h₁,h₂⟩
  filter_upwards [hd,eventually_eventually_nhds.mpr he] with t ht hu
  exact ht.congr_of_eventuallyEq hu

theorem jet_point (hx : x ∈ smoothOpen hr i) {u : V} {B : ℝ} (hb : 0 ≤ B)
    {F : ℂ → Model d₀} (hf : ContDiffAt ℂ ∞ F 0) (he : F 0 = c₀ x)
    (hd : deriv F 0 = c₀ u)
    (h : ∀ ξ ∈ ({1,Complex.I} : Set ℂ), JetBound (N.value i ∘ diameter F ξ) B) :
    ‖N.slope i x u‖ ≤ discBound B ∧ N.levi i x u (J₀ u) ≤ discBound B := by
  obtain ⟨hs,hℓ⟩ := disc_slope_levi (N := N) hx hf he hd
  have h₁ := (jet_estimate (h 1 (by simp))).2
  obtain ⟨h₂,h₃⟩ := jet_estimate (h Complex.I (by simp))
  have hc : 0 ≤ (4 * π)⁻¹ := by positivity
  constructor
  · rw [hs,norm_mul,Real.norm_of_nonneg hc,discBound]
    exact mul_le_mul_of_nonneg_left (h₂.trans (by linarith)) hc
  rw [hℓ,neg_mul,← mul_neg,discBound]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Real.norm_eq_abs,abs_le] at h₁ h₃
  linarith

theorem controlled_ratios {p : V} {f : V → ℝ} {r : Fin n → V → ℝ}
    (hpos : ∀ y ∈ smoothOpen hr i, N.Positive i y)
    (hw : ∀ y ∈ smoothOpen hr i, N.value i y =
      2 * π ^ 2 * Real.log (f y) + ∑ k, L k ^ 2 / 2 * Real.log (r k y))
    (hd : RatioAxes hr i p f r) : N.Controlled i p := by
  intro E
  obtain ⟨B,hB,he⟩ := hd E
  let a : ℝ := (2 * d₀ : ℕ) * discBound (cost L B)
  have hc := cost_nonneg L hB
  have ha : 0 ≤ a := mul_nonneg (by positivity) (disc_bound_nonneg hc)
  refine ⟨max a ((2 * d₀ : ℕ) * a),ha.trans (le_max_left _ _),?_⟩
  filter_upwards [he] with z hz
  intro hu
  have hk (k : Slots) :
      ‖N.slope i z (E.frame z (unitVector k))‖ ≤ discBound (cost L B) ∧
      N.levi i z (E.frame z (unitVector k)) (J₀ (E.frame z (unitVector k))) ≤
        discBound (cost L B) := by
    obtain ⟨F,hf,h₀,hd',hξ⟩ := hz hu k
    apply jet_point hu hc hf h₀ hd'
    intro ξ h
    obtain ⟨h₁,h₂⟩ := hξ ξ h
    apply jet_congr (size_jet (L := L) h₁ h₂)
    have ht := (diameter_smooth hf ξ).continuousAt.tendsto
    rw [diameter_zero,h₀,ContinuousLinearEquiv.symm_apply_apply] at ht
    exact (ht.eventually ((smooth_open hr i).eventually_mem hu)).mono fun _ h' => hw _ h'
  constructor
  · intro v
    have hh := coordinate_bound (slopeMap (E.frame z) N i z) (B := discBound (cost L B))
      (fun k => (hk k).1) v
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  intro v w
  have hh := matrix_bound hu (hpos z hu) (E.frame z) (B := discBound (cost L B))
    (fun k => (hk k).2) v w
  exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
