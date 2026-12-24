import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFibreValue

/-! The same potential is used for the direct collar bound and all second derivative tests. -/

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

variable {hr} (μ : SourceMetric hr) (U : Surface.UniformizesCurves hr)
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


theorem raw_panel_cuff_class (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    {κ : Type} [Finite κ] {b : κ → ℂ → ℝ} (hb : ∀ j, Integrable (b j))
    (hp : ∀ i, ∀ x, ∀ hx : x ∈ smoothOpen hr i,
      ∃ S, Nonempty (Panels (rawDensity μ U hx S) b))
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C₀)
    (ha : RatioAtlas hr (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J
      (rawValue μ U hW)) : HasCuffClass hr (cohomologyData g n) := by
  let _ := Fintype.ofFinite κ
  have hc (i) (x) (hx : x ∈ smoothOpen hr i) :=
    raw_finite_of_panels μ U hW hb hx (hp i x hx).choose (hp i x hx).choose_spec.some
  apply bounded_cuff_class hr hσ J _ (raw_invariant μ U hW (fun i x hx =>
    (hc i x hx).1)) ha
  intro i p h _
  obtain ⟨L, hL⟩ := deligneValue_bound μ hW hd hf i h
  refine ⟨L + 2 * π ^ 2 * ∑ j, ∫ z, b j z, ?_⟩
  filter_upwards [hL] with x he hx
  exact (hc i x hx).2.trans (add_le_add (he hx) le_rfl)

theorem raw_singular_cuff_class (hd : 0 < d₀) (hf : FlatAtSites hr (forget hr).nodeLocus μ)
    {B : ℝ} (hB : 0 ≤ B) {K : Set ℂ} (hk : IsCompact K)
    (α : Type) [Finite α] {β : Type} [Finite β] (a : β → ℝ)
    (h : ∀ i, ∀ x, ∀ hx : x ∈ smoothOpen hr i,
      ∃ (S : Forget.Fibre.System (forget hr) ((domains hr).curve i (c₀ x)))
        (f : α → ℂ → ℝ) (C : β → CollarPatch B),
        (∀ j, ∀ᵐ z, ‖f j z‖ ≤ K.indicator (fun _ => B) z) ∧
        Nonempty (Panels (rawDensity μ U hx S) (fun j z => ‖pieceDensity f a C j z‖)))
    {σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0}
    (hσ : WaistSection (actualWPPants g n hr) σ) (J : Identification g C₀)
    (ha : RatioAtlas hr (sectionFN (actualWPStableFN g n hr 0 (fun _ => le_rfl)) hσ) J
      (rawValue μ U hW)) : HasCuffClass hr (cohomologyData g n) := by
  refine raw_panel_cuff_class μ U hW hd hf (cap_integrable K B α a hk) ?_ hσ J ha
  intro i x hx
  obtain ⟨S, f, C, hu, ⟨P⟩⟩ := h i x hx
  refine ⟨S, ⟨⟨P.coord, P.smooth, P.cover, ?_⟩⟩⟩
  intro j
  filter_upwards [P.bound j, cap_of_metric K B α a hB f C hu j] with z hz he
  exact hz.trans he


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
