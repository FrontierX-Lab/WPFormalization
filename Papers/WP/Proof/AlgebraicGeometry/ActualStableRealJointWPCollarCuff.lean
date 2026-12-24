import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneCuff
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarFamily

/-! Cuff-class comparison allowing singular hyperbolic terms in the Deligne energy. -/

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

variable {hr} (μ : SourceMetric hr) {W : NormalWindows (frames hr)}
  (hW : AdaptedWindows W)
open Extension Physical.Holonomy WPSource BorderedWP
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "P₀" => actualWPPeripheral g n hr
local notation "C₀" => actualBorderedInversePrecompositionAction P₀ (0 : Fin n → ℝ)
  (actualGeometricMarkingGroup P₀)

open Physical.Boundary
local notation "Q" => Pieces.Orbits (domains hr)
local notation "R" => ℝ × ℝ

theorem collar_cuff_class (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    {B : ℝ} (hB : 0 ≤ B) {K : Set R} (hk : IsCompact K)
    {f : Q × R → ℝ} (hc : ContinuousOn f (univ ×ˢ K)) {ι : Type} [Fintype ι]
    (a : ι → ℝ) (C : Q → ι → CollarPatch B)
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C₀)
    (ha : RatioAtlas hr (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J
      (deligneEnergy μ hW (fibreEnergy hr K f a C))) :
    HasCuffClass hr (cohomologyData g n) := by
  obtain ⟨M, hM⟩ := fibre_energy_bound hr hB hk hc a C
  exact deligneEnergy_class μ hW _ hd hf hM hσ J ha

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
