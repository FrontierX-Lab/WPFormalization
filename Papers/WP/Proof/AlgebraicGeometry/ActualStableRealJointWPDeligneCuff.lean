import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeligneBound

/-! The cuff class for actual Deligne heights and for invariant energy variations. -/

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

theorem deligne_cuff_class (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C₀)
    (ha : RatioAtlas hr (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J
      (deligneValue μ hW)) : HasCuffClass hr (cohomologyData g n) :=
  bounded_cuff_class hr hσ J _ (deligneValue_invariant μ hW) ha
    (fun i _ hp _ => deligneValue_bound μ hW hd hf i hp)

variable (Φ : (domains hr).Orbits → ℝ)

def deligneEnergy (i : Idx) (x : V) : ℝ := by
  classical
  exact deligneValue μ hW i x + 2 * π ^ 2 *
    if h : x ∈ smoothOpen hr i then Φ ((domains hr).orbit ⟨i, c₀ x, h.1⟩) else 0

theorem deligneEnergy_invariant : InvariantDifference hr 0 (deligneEnergy μ hW Φ) := by
  intro a x hx hs
  let i := (charts hr).C.source a
  let j := (charts hr).C.target a
  let y := (charts hr).C.arrow a x
  have ht := (smooth_arrow hr a hx).mp hs
  have e := ((charts hr).comparison i j ⟨x, hs.1⟩ ⟨y, ht.1⟩).mpr ⟨a, rfl, rfl, hx, rfl⟩
  have hv : (domains hr).orbit ⟨i, c₀ x, hs.1⟩ = (domains hr).orbit ⟨j, c₀ y, ht.1⟩ :=
    ((domains hr).orbit_eq _ _).mpr e
  have hh := deligneValue_invariant μ hW a x hx hs
  rw [deligneEnergy, deligneEnergy, dite_eq_left hs, dite_eq_left ht,
    add_sub_right_comm, hh, add_sub_right_comm]
  exact congrArg (fun q => _ + 2 * π ^ 2 * Φ q) hv

theorem deligneEnergy_class (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    {B : ℝ} (hΦ : ∀ q, ‖Φ q‖ ≤ B)
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C₀)
    (ha : RatioAtlas hr (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J
      (deligneEnergy μ hW Φ)) : HasCuffClass hr (cohomologyData g n) := by
  apply bounded_cuff_class hr hσ J _ (deligneEnergy_invariant μ hW Φ) ha
  intro i p hp _
  obtain ⟨C, hc⟩ := deligneValue_bound μ hW hd hf i hp
  refine ⟨C + 2 * π ^ 2 * B, ?_⟩
  filter_upwards [hc] with x hx hs
  rw [deligneEnergy, dite_eq_left hs]
  refine (norm_add_le _ _).trans (add_le_add (hx hs) ?_)
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 2 * π ^ 2 by positivity)]
  exact mul_le_mul_of_nonneg_left (hΦ _) (by positivity)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
