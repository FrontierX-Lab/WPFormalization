import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneTransfer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDelignePartitions

/-! Passage to nonsmooth metrics by convergence of the upper variation densities. -/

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

variable {κ : Type} [Fintype κ]

def Regularizes (hx : x ∈ smoothOpen hr i) (g : κ → ℂ → ℝ) : Prop :=
  ∃ (S : Sys) (_ : S.Isolates (Set.range (Y).prestable.marks))
    (D : ℕ → Partition κ) (f : ℕ → κ → ℂ → ℝ),
    (∀ j, Nonempty (Transfer (variationPartition hx S) (D j)
      (unweightedVariation μ (ν j) hx S) (f j))) ∧
    (∀ j k, Continuous (fun z => (D j).wt k z * f j k z)) ∧
    ∀ k, ∃ M : ℂ → ℝ, Integrable M ∧
      (∀ j, ∀ᵐ z, ‖(D j).wt k z * f j k z‖ ≤ M z) ∧
      ∀ᵐ z, Tendsto (fun j => (D j).wt k z * f j k z) atTop (𝓝 (g k z))

theorem deligne_limit {hx : x ∈ smoothOpen hr i} {g : κ → ℂ → ℝ}
    (h : Regularizes μ ν hx g) :
    Tendsto (fun j => deligneValue (ν j) hW i x) atTop
      (𝓝 (deligneValue μ hW i x + 2 * π ^ 2 * ∑ k, ∫ z, g k z)) := by
  obtain ⟨S, hS, D, f, hT, hc, hg⟩ := h
  have he (j : ℕ) : deligneValue (ν j) hW i x = deligneValue μ hW i x +
      2 * π ^ 2 * ∑ k, ∫ z, (D j).wt k z * f j k z :=
    (deligne_anomaly μ (ν j) hW hW hx S hS).2.trans
      (congrArg (fun a => deligneValue μ hW i x + 2 * π ^ 2 * a)
        (Physical.Boundary.compact_transfer (hT j).some
          (variation_continuous μ (ν j) hx S) (hc j)))
  simp_rw [he]
  refine tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_finsetSum _ ?_))
  intro k _
  obtain ⟨M, hi, hm, hl⟩ := hg k
  exact tendsto_integral_of_dominated_convergence M
    (fun j => (hc j k).aestronglyMeasurable) hi hm hl

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
