import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMetricMeasurable

/-! Recover the WP class from charts for the actual singular metric alone. -/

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


open Physical.Boundary
local notation "d₁" => WP.dimension g (n + 1)
local notation "R₁" => comparisons hr₁
local notation "J₁" => Index (families hr₁)

variable {hr} (μ : SourceMetric hr) (N : InteriorSource hr)
    {W : NormalWindows (frames hr)} (hW : AdaptedWindows W)
    {i : Index (families hr)} {x : RealModel (WP.dimension g n)}

local notation "Y" => Pieces.curve (domains hr) i (c₀ x)
local notation "Sys" => Forget.Fibre.System (forget hr) (Y)

open Moving.FibreIntegral Moving.FibreIntegral.Relative.Density

open Forget.Fibre Physical.Liouville
open Extension Physical.Holonomy WPSource BorderedWP
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "P₀" => actualWPPeripheral g n hr
local notation "C₀" => actualBorderedInversePrecompositionAction P₀ (0 : Fin n → ℝ)
  (actualGeometricMarkingGroup P₀)


theorem panel_cuff_class (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    {κ : Type} [Finite κ] {b : κ → ℂ → ℝ} (hb : ∀ j, Integrable (b j))
    (hp : ∀ i, ∀ x, ∀ hx : x ∈ smoothOpen hr i,
      ∃ S, Nonempty (Panels (interiorDensity μ N hx S) b))
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C₀)
    (ha : RatioAtlas hr (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J
      (interiorValue μ N hW)) : HasCuffClass hr (cohomologyData g n) := by
  let _ := Fintype.ofFinite κ
  have hc (i) (x) (hx : x ∈ smoothOpen hr i) :=
    finite_of_panels μ N hW hb hx (hp i x hx).choose (hp i x hx).choose_spec.some
  apply bounded_cuff_class hr hσ J _ (interior_invariant μ N hW (fun i x hx =>
    (hc i x hx).1)) ha
  intro i p h _
  obtain ⟨L, hL⟩ := deligneValue_bound μ hW hd hf i h
  refine ⟨L + 2 * π ^ 2 * ∑ j, ∫ z, b j z, ?_⟩
  filter_upwards [hL] with x he hx
  exact (hc i x hx).2.trans (add_le_add (he hx) le_rfl)

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
