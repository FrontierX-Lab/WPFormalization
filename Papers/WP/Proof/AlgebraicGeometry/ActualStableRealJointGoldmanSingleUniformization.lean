import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleBounded
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalRealization

/-! One local marked uniformization supplies the orbit identification for four punctures. -/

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

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "C₁" => actualBorderedInversePrecompositionAction (P₀) 0
  (actualGeometricMarkingGroup (P₀))
local notation "F₁" => actualWPStableFN g n hr 0 (fun _ => le_rfl)

local notation "c₀" => complexify (WP.dimension g n)

def SingleUniformization (f : Idx → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ r : V → MarkedRepresentation (P₀) 0,
    ∀ᶠ z in 𝓝 y, Regular r z ∧
      (∃ _ : Smooth ((domains hr).curve i (c₀ z)).prestable.projection,
        Surface.UniformizedBy hr ((domains hr).curve i (c₀ z)) (r z)) ∧
      RatioReadout (intrinsicFN (F₁)) (f i) (toMarkedClass ∘ r) z

theorem covers_single {f : Idx → V → ℝ} (h : SingleUniformization (hr := hr) f) :
    Surface.UniformizesCurves hr := by
  intro Y hY
  obtain ⟨i, z, hz, ⟨e⟩⟩ := (domains hr).covers (atlas hr) Y
  let y := (c₀).symm z
  have hy : c₀ y = z := (c₀).apply_symm_apply _
  have he : Nonempty (Y ⟶ (domains hr).curve i (c₀ y)) := by
    rw [hy]
    exact ⟨e⟩
  have hm : y ∈ smoothOpen hr i := ⟨hy.symm ▸ hz, smooth_transfer he.some hY⟩
  obtain ⟨r, hu⟩ := h i y hm
  obtain ⟨hs, q, hq⟩ := hu.self_of_nhds.2.1
  refine ⟨r y, (Surface.analyticTransport hr he.some).trans q, fun j => ?_⟩
  change q (Surface.transport hr he.some (Surface.marked hr j)) = _
  rw [Surface.transport_marked, hq]

theorem four_bounded_cuff {hr : 2 < 2 * 0 + 4} {f : Index (families hr) →
      RealModel (WP.dimension 0 4) → ℝ}
    (hf : InvariantDifference hr 0 f) (ha : SingleUniformization (hr := hr) f)
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖f i x‖ ≤ B) :
    HasCuffClass hr (cohomologyData 0 4) := by
  let hu := covers_single ha
  refine single_bounded_cuff (by decide) (Surface.genusZero_identification hr hu) hf ?_ hb
  intro i y hy
  obtain ⟨r, hr'⟩ := ha i y hy
  refine ⟨toMarkedClass ∘ r, ?_⟩
  filter_upwards [hr'] with z hz
  obtain ⟨hs, h⟩ := hz.2.1
  exact ⟨represented_raw hz.1, ⟨hs, Surface.UniformizedBy.unique hr _ (r z)
    (hu ((domains hr).curve i (complexify _ z))).choose_spec h⟩, hz.2.2⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
