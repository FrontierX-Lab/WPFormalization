import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanJacobianBounded

/-! One pointed uniformization and one real Jacobian identify the four-puncture class. -/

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

def PointedJacobian (f : Idx → V → ℝ) : Prop :=
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ r : V → MarkedRepresentation (P₀) 0,
    ∀ᶠ z in 𝓝 y, (∃ _ : Smooth ((domains hr).curve i (c₀ z)).prestable.projection,
      Surface.UniformizedBy hr ((domains hr).curve i (c₀ z)) (r z)) ∧
        ContDiffAt ℝ 1 (coords (intrinsicFN (F₁)) ∘ toMarkedClass ∘ r) z ∧
        0 < leviCoefficient (f i) z ∧
        leviCoefficient (f i) z = fnJacobian (intrinsicFN (F₁)) (toMarkedClass ∘ r) z

theorem covers_jacobian {f : Idx → V → ℝ} (h : PointedJacobian (hr := hr) f) :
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
  obtain ⟨hs, q, hq⟩ := hu.self_of_nhds.1
  refine ⟨r y, (Surface.analyticTransport hr he.some).trans q, fun j => ?_⟩
  change q (Surface.transport hr he.some (Surface.marked hr j)) = _
  rw [Surface.transport_marked, hq]

theorem four_jacobian_bounded {hr : 2 < 2 * 0 + 4} {f : Index (families hr) →
      RealModel (WP.dimension 0 4) → ℝ}
    (hf : InvariantDifference hr 0 f)
    (hs : ∀ i, ∀ x ∈ smoothOpen hr i, ContDiffAt ℝ ∞ (f i) x)
    (ha : PointedJacobian (hr := hr) f)
    (hb : ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ‖f i x‖ ≤ B) :
    HasCuffClass hr (cohomologyData 0 4) := by
  let hu := covers_jacobian ha
  refine jacobian_bounded_cuff (by decide) (Surface.genusZero_identification hr hu) hf hs ?_ hb
  intro i y hy
  obtain ⟨r, hr'⟩ := ha i y hy
  refine ⟨toMarkedClass ∘ r, ?_⟩
  filter_upwards [hr'] with z hz
  obtain ⟨hs', h⟩ := hz.1
  exact ⟨⟨hs', Surface.UniformizedBy.unique hr _ (r z)
    (hu ((domains hr).curve i (complexify _ z))).choose_spec h⟩, hz.2⟩

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
