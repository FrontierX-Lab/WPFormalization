import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleLogJet

/-! Combine the logarithmic estimates with the marked determinant coefficients. -/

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


theorem jet_add {f g : ℝ → ℝ} {B C : ℝ} (hf : JetBound f B) (hg : JetBound g C) :
    JetBound (fun t => f t + g t) (B + C) := by
  obtain ⟨d,e,hd,he,h₁,h₂⟩ := hf
  obtain ⟨p,q,hp,hq,h₃,h₄⟩ := hg
  refine ⟨d+p,e+q,?_,he.add hq,?_,?_⟩
  · filter_upwards [hd,hp] with t ht hu
    exact ht.add hu
  · exact (norm_add_le _ _).trans (add_le_add h₁ h₃)
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add h₂ h₄)

theorem jet_scale {f : ℝ → ℝ} {B : ℝ} (hf : JetBound f B) {c : ℝ} (hc : 0 ≤ c) :
    JetBound (fun t => c * f t) (c * B) := by
  obtain ⟨d,e,hd,he,h₁,h₂⟩ := hf
  refine ⟨fun t => c * d t,c * e,hd.mono fun _ h => h.const_mul c,he.const_mul c,?_,?_⟩
  · rw [norm_mul,Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h₁ hc
  rw [norm_mul,Real.norm_of_nonneg hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left h₂ hc

theorem jet_sum {f : Fin n → ℝ → ℝ} {B : Fin n → ℝ} (hf : ∀ k, JetBound (f k) (B k)) :
    JetBound (fun t => ∑ k, f k t) (∑ k, B k) := by
  choose d e hd he h₁ h₂ using hf
  refine ⟨fun t => ∑ k, d k t,∑ k, e k,?_,?_,?_,?_⟩
  · filter_upwards [eventually_all.mpr hd] with t ht
    exact HasDerivAt.fun_sum fun k _ => ht k
  · exact HasDerivAt.fun_sum fun k _ => he k
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h₁ k)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h₂ k)

def cost (L : Fin n → ℝ) (B : ℝ) :=
  2 * π ^ 2 * ratioBound B + ∑ k, L k ^ 2 / 2 * ratioBound B

theorem cost_nonneg (L : Fin n → ℝ) {B : ℝ} (hb : 0 ≤ B) : 0 ≤ cost L B := by
  unfold cost ratioBound
  positivity

theorem size_jet {f : ℝ → ℝ} {r : Fin n → ℝ → ℝ} {B : ℝ} (hf : RatioDisc f B)
    (hr : ∀ k, RatioDisc (r k) B) :
    JetBound (fun t => 2 * π ^ 2 * Real.log (f t) +
      ∑ k, L k ^ 2 / 2 * Real.log (r k t)) (cost L B) :=
  jet_add (jet_scale (jet_log hf) (by positivity : 0 ≤ 2 * π ^ 2))
    (jet_sum fun k => jet_scale (jet_log (hr k)) (by positivity : 0 ≤ L k ^ 2 / 2))


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
