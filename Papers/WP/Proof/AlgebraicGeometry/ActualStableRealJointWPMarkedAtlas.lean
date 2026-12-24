import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuffInput
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPOrbitIdentification

/-! Lifting actual smooth fibres to marked hyperbolic representations. -/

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

variable (hr) in
def MarkedAtlas (f : Index (families hr) → V → ℝ)
    (F : ClassicalFNCoordinates (actualWPPants g n hr) 0) : Prop :=
  let M := actualGeometricMarkingGroup P₀
  let C := actualBorderedInversePrecompositionAction P₀ 0 M
  ∀ i, ∀ y ∈ smoothOpen hr i, ∃ r : V → MarkedRepresentation P₀ 0,
    (∀ᶠ z in 𝓝 y, ∃ (_ : Smooth ((domains hr).curve i (c₀ z)).prestable.projection),
       Surface.UniformizedBy hr ((domains hr).curve i (c₀ z)) (r z)) ∧
    ∀ b : MappingClass P₀ M, ∀ᶠ z in 𝓝 y,
      RatioReadout F (f i) (BorderedWP.move P₀ 0 C b ∘ toMarkedClass ∘ r) z

theorem MarkedAtlas.uniformizes {w : Index (families hr) → V → ℝ}
    {F₀ : ClassicalFNCoordinates (actualWPPants g n hr) 0}
    (h : MarkedAtlas hr w F₀) : Surface.UniformizesCurves hr := by
  intro Y hY
  obtain ⟨i,z,hz,⟨e⟩⟩ := (domains hr).covers (atlas hr) Y
  let y := (c₀).symm z
  have hy : c₀ y = z := (c₀).apply_symm_apply _
  have he : Nonempty (Y ⟶ (domains hr).curve i (c₀ y)) := by
    rw [hy]
    exact ⟨e⟩
  have hm : y ∈ smoothOpen hr i := ⟨hy.symm ▸ hz, smooth_transfer he.some hY⟩
  obtain ⟨r, hu, _⟩ := h i y hm
  obtain ⟨hs, u, hm⟩ := hu.self_of_nhds
  refine ⟨r y, (Surface.analyticTransport hr he.some).trans u, fun j => ?_⟩
  change u (Surface.transport hr he.some (Surface.marked hr j)) = _
  rw [Surface.transport_marked, hm]

end Periods
end Goldman
end Holonomy
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
