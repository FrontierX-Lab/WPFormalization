import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLocalCuffData
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalOrbit

/-! Genus-zero cuff data identify the quotient with no assumption on algebraicity of maps. -/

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
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

namespace Physical.Holonomy.Goldman.Periods

open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP
open Origin WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable {n : ℕ} {hr : 2 < 2 * 0 + n}
local notation "V" => RealModel (WP.dimension 0 n)
local notation "c₀" => complexify (WP.dimension 0 n)

theorem MarkedAtlas.genusZero_ratio {w : Index (families hr) → V → ℝ}
    {F₀ : ClassicalFNCoordinates (actualWPPants 0 n hr) 0}
    (h : MarkedAtlas hr w F₀)
    (ha : Surface.AlgebraizesSurfaces hr) :
    RatioAtlas hr F₀ (Surface.genusZero_orbitIdentification hr h.uniformizes ha) w := by
  intro i y hy
  obtain ⟨r, hu, hb⟩ := h i y hy
  refine ⟨toMarkedClass ∘ r, ?_, hb⟩
  filter_upwards [hu] with z hz
  obtain ⟨hs, hdr⟩ := hz
  exact ⟨hs, Surface.UniformizedBy.unique hr _ (r z)
    (h.uniformizes ((domains hr).curve i (c₀ z))).choose_spec hdr⟩

theorem LocalCuffData.genusZero_cuffs (h : LocalCuffData hr)
    (ha : Surface.AlgebraizesSurfaces hr) :
    CuffInput hr := by
  obtain ⟨σ, hσ, w, hw, hu, hd⟩ := h
  exact ⟨σ, hσ, Surface.genusZero_orbitIdentification hr hu.uniformizes ha,
    w, hw, hu.genusZero_ratio ha, hd⟩

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
