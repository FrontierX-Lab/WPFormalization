import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldLogCover

/-! A primitive parabolic endpoint allows only a single signed turn. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.ConformalWitness.FiniteCuspCap
local notation "SL₂" => SL(2, ℝ)
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ

local notation "Ω" => (2 * (Real.pi : ℂ) * Complex.I)

theorem waist_log_unit {r : ℝ} {a : ℂ} (ha : a ∈ ball (0 : ℂ) r)
    {f : ℂ → FilledPoint Γ}
    (hf : ∀ w ∈ closedBall (0 : ℂ) r, ContinuousAt f w)
    (ho : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ a → f w ∈ range (oldPoint Γ))
    {P : ℝ → ℍ} (hc : Continuous P) {X B : ℝ → ℂ} (hb : Continuous B)
    (hB : ∀ s, Complex.exp (B s) = X s - a)
    (he : ∀ s, X s ∈ closedBall (0 : ℂ) r ∧ f (X s) = oldPoint Γ (π₀ (P s)))
    {d : Γ} (hd : d ∈ primitiveParabolics Γ) {s t : ℝ}
    (ht : P t = (d : SL₂) • P s) {k : ℤ} (hk : B t = B s + (k : ℂ) * Ω) :
    k = 1 ∨ k = -1 := by
  obtain ⟨b,hb'⟩ := waist_log_cover Γ ha hf ho hc hb hB he
  have hi (c : Γ) (n : ℕ) (h : (c ^ n : Γ) • P s = P t) : n = 1 := by
    have heq : c ^ n = d := IsCancelSMul.right_cancel _ _ (P s) (h.trans ht)
    have hn : n ≠ 0 := by
      rintro rfl
      rw [pow_zero] at heq
      exact hd.1 heq.symm
    have hn' : ¬ 2 ≤ n := fun h' => hd.2.2 c n h' heq
    omega
  cases k with
  | ofNat n =>
    have h := hi b n (hb' s t n (by simpa using hk)).symm
    exact Or.inl (by rw [h]; rfl)
  | negSucc n =>
    have h : B s = B t + ((n + 1 : ℕ) : ℂ) * Ω := by
      rw [hk,Int.cast_negSucc,neg_mul]
      abel
    have hu : P s = (b ^ (n + 1) : Γ) • P t := hb' t s (n + 1) h
    have hn := hi b⁻¹ (n + 1) (by
      rw [inv_pow,hu,inv_smul_smul])
    omega

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
