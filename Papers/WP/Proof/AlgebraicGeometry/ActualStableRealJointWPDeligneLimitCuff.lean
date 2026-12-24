import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneLimitJump
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneEndCaps

/-! The original WP class for regularizations controlled on the thick region and logarithmic
  ends. -/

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


variable {hr} (μ : SourceMetric hr) (ν : ℕ → SourceMetric hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density
open Extension Physical.Holonomy WPSource BorderedWP
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "P₀" => actualWPPeripheral g n hr
local notation "C₀" => actualBorderedInversePrecompositionAction P₀ (0 : Fin n → ℝ)
  (actualGeometricMarkingGroup P₀)

open Physical.Boundary

theorem limit_cuff_class (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    {B : ℝ} (hB : 0 ≤ B) {K : Set ℂ} (hk : IsCompact K)
    (α : Type) [Fintype α] {β : Type} [Fintype β] (a : β → ℝ)
    (h : ∀ i, ∀ x, ∀ hx : x ∈ smoothOpen hr i,
      ∃ (f : α → ℂ → ℝ) (C : β → CollarPatch B),
        (∀ j, ∀ᵐ z, ‖f j z‖ ≤ K.indicator (fun _ => B) z) ∧
        Regularizes μ ν hx (pieceDensity f a C))
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C₀)
    (ha : RatioAtlas hr (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J
      (limitingValue ν hW)) : HasCuffClass hr (cohomologyData g n) := by
  have ht : InvariantDifference hr 0 (limitingValue ν hW) := by
    apply limiting_invariant
    intro i x hx
    obtain ⟨f, C, _, he⟩ := h i x hx
    rw [limiting_formula μ ν hW he]
    exact deligne_limit μ ν hW he
  apply bounded_cuff_class hr hσ J _ ht ha
  intro i p hp _
  obtain ⟨L, hL⟩ := deligneValue_bound μ hW hd hf i hp
  refine ⟨L + 2 * π ^ 2 * totalCap a α K B, ?_⟩
  filter_upwards [hL] with x he hx
  obtain ⟨f, C, hu, hv⟩ := h i x hx
  rw [limiting_formula μ ν hW hv]
  refine (norm_add_le _ _).trans (add_le_add (he hx) ?_)
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * π ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_left (piece_bound f a C hB hk hu) (by positivity)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
