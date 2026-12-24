import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPMarkedAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitIdentification

/-! The physical quotient and its stabilizers follow from marked local data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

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

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)

variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
namespace Holonomy
local notation "X₀" => BorderedWP.MarkedClass P L

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise

open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP

variable {hr}

open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal


local notation "P₀" => actualWPPeripheral g n hr
local notation "c₀" => complexify (WP.dimension g n)

theorem MarkedAtlas.ratio {w : Index (families hr) → V → ℝ}
    {F₀ : ClassicalFNCoordinates (actualWPPants g n hr) 0}
    (h : MarkedAtlas hr w F₀)
    (ha : Surface.AlgebraizesSurfaces hr) (hm : Surface.AlgebraicMaps hr) :
    RatioAtlas hr F₀ (Surface.orbitIdentification hr h.uniformizes ha hm) w := by
  intro i y hy
  obtain ⟨r, hu, hb⟩ := h i y hy
  refine ⟨toMarkedClass ∘ r, ?_, hb⟩
  filter_upwards [hu] with z hz
  obtain ⟨hs, hdr⟩ := hz
  exact ⟨hs, Surface.UniformizedBy.unique hr _ (r z)
    (h.uniformizes ((domains hr).curve i (c₀ z))).choose_spec hdr⟩

variable (hr) in
def LocalCuffData : Prop :=
  let F := actualWPStableFN g n hr 0 (fun _ => le_rfl)
  ∃ (σ : PositiveInternalCuffLengths g n → MarkedClass P₀ 0)
    (hσ : WaistSection (actualWPPants g n hr) σ)
    (w : Index (families hr) → V → ℝ),
    InvariantDifference hr 0 w ∧ MarkedAtlas hr w (sectionFN F hσ) ∧
      ∀ i, ∀ p ∈ (charts hr).C.chart i, p ∉ smoothOpen hr i → AxisDiscs hr i p (w i)

theorem LocalCuffData.cuffs (h : LocalCuffData hr)
    (ha : Surface.AlgebraizesSurfaces hr) (hm : Surface.AlgebraicMaps hr) :
    CuffInput hr := by
  obtain ⟨σ, hσ, w, hw, hu, hd⟩ := h
  exact ⟨σ, hσ, Surface.orbitIdentification hr hu.uniformizes ha hm,
    w, hw, hu.ratio ha hm, hd⟩

end Periods
end Goldman
end Holonomy
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
