import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleDiameter

/-! Two orthogonal oscillations bound the slope and the diagonal Levi value. -/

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


def ThroughDisc (f : V → ℝ) (x u : V) (B : ℝ) : Prop :=
  ∃ F : ℂ → Model d₀, ContDiffAt ℂ ∞ F 0 ∧ F 0 = c₀ x ∧ deriv F 0 = c₀ u ∧
    DiscOscillation (f ∘ diameter F 1) B ∧ DiscOscillation (f ∘ diameter F Complex.I) B

theorem disc_slope_levi (hx : x ∈ smoothOpen hr i) {F : ℂ → Model d₀}
    (hf : ContDiffAt ℂ ∞ F 0) (he : F 0 = c₀ x) {u : V} (hd : deriv F 0 = c₀ u) :
    N.slope i x u = (4 * π)⁻¹ * deriv (N.value i ∘ diameter F Complex.I) 0 ∧
    N.levi i x u (J₀ u) =
      -(4 * π)⁻¹ * (deriv (deriv (N.value i ∘ diameter F 1)) 0 +
        deriv (deriv (N.value i ∘ diameter F Complex.I)) 0) := by
  have hq (ξ) : diameter F ξ 0 = x := by
    rw [diameter_zero,he,ContinuousLinearEquiv.symm_apply_apply]
  have hs (ξ) : ContDiffAt ℝ ∞ (N.value i) (diameter F ξ 0) := by
    rw [hq]
    exact N.smooth i x hx
  have ht := (curved_derivative (hs 1) (diameter_smooth hf 1)).2
  obtain ⟨h',ht'⟩ := curved_derivative (hs Complex.I) (diameter_smooth hf Complex.I)
  have hv : deriv (diameter F 1) 0 = u := by
    rw [(diameter_jet hf 1).1,hd,one_smul,ContinuousLinearEquiv.symm_apply_apply]
  obtain ⟨h₁,h₂⟩ := opposite_jets hf
  rw [hq,hv] at ht
  rw [hq,h₁,hv] at h'
  rw [hq,h₁,h₂,hv,map_neg] at ht'
  constructor
  · rw [h']
    rfl
  rw [ht,ht']
  simp only [Scalar.levi,second_directional _ _ (N.smooth i x hx)]
  rw [rotation_two,map_neg]
  ring

def discBound (B : ℝ) := (4 * π)⁻¹ * (4 * B)

theorem disc_bound_nonneg {B : ℝ} (hb : 0 ≤ B) : 0 ≤ discBound B := by
  unfold discBound
  positivity

theorem disc_point (hx : x ∈ smoothOpen hr i) {u : V} {B : ℝ} (hb : 0 ≤ B)
    (h : ThroughDisc (N.value i) x u B) :
    ‖N.slope i x u‖ ≤ discBound B ∧ N.levi i x u (J₀ u) ≤ discBound B := by
  obtain ⟨F,hf,he,hd,ha,hb'⟩ := h
  obtain ⟨hs,hℓ⟩ := disc_slope_levi (N := N) hx hf he hd
  have h₁ := (disc_estimate ha).2
  obtain ⟨h₂,h₃⟩ := disc_estimate hb'
  have hc : 0 ≤ (4 * π)⁻¹ := by positivity
  constructor
  · rw [hs,norm_mul,Real.norm_of_nonneg hc,discBound]
    exact mul_le_mul_of_nonneg_left (h₂.trans (by linarith)) hc
  rw [hℓ,neg_mul,← mul_neg,discBound]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Real.norm_eq_abs,abs_le] at h₁ h₃
  linarith


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
