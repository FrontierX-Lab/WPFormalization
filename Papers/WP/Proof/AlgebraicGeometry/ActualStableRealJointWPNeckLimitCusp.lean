import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLimitOrdinary
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLimitOpen

/-! Compact subsets of convergent marked planes cannot approach a retained cusp. -/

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


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "V₀" => RealModel (WP.dimension g n)
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "Class" => BorderedWP.MarkedClass (P₀) 0


variable (i : Index (families h))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₀" y:max => Pieces.curve (domains h) i (c₀ y)
local notation "base" => StableMarkedFamilyOver.family (Pieces.family (domains h) i)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "v₀" y:max => LocalChart.point (FramedChart.coordinates (domains h i)) (c₀ y)
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Metric Brody WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "marks" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable base)
local notation "O" => IsLocalRing.closedPoint ℂ
local notation "SL₂" => SL(2, ℝ)

attribute [local instance] finiteType PointedPrestableFamily.lfp PointedPrestableFamily.proper
local notation "κ₀" => StableMarkedFamilyOver.ground (Pieces.family (domains h) i)
local notation "p₀" => (pr) ≫ (κ₀)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (domains h i))

variable {I : Type} (l : Ultrafilter I) (u : I → RealModel (WP.dimension g n))
    {x : RealModel (WP.dimension g n)}
    (hx : x ∈ Physical.smoothOpen h i)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))
local notation "F" j:max => (plane h i (he j))

local notation "H" j:max => (whole h i (he j))
local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))


include hx hu he in
theorem no_cusp_limit {r₀ : Raw} (hr : Tendsto r L (𝓝 r₀))
    (z : I → ℍ) (hz : ∃ a, Tendsto z L (𝓝 a)) (k : Fin n)
    (hc : Converges (fun j => plane h i (he j) (z j)) L (v₀ x ≫ marks k)) : False := by
  obtain ⟨b,q,hb,hq,ho,ht⟩ := finite_ordinary h i l u hx hu
  obtain ⟨w,hw,hw'⟩ := cell_value h i l u r he b hb ht
  have h₂ : ∃ t, Tendsto w L (𝓝 t) := by
    by_contra hn
    obtain ⟨c,hc,hc'⟩ := escape l hr _ w hw hn
    exact not_short h i l u hx.1 hu r he w q hq ho hw' c hc hc'
  obtain ⟨s,hs⟩ := hz
  obtain ⟨t,ht'⟩ := h₂
  have hk : IsClopen (locus h i l u r he (v₀ x ≫ marks k)) :=
    ⟨closed_locus h i l u hx.1 hu r he _,open_label h i l u hx.1 hu r he k⟩
  have hk' := hk.eq_univ ⟨s,stationary h i l u hx.1 hu r he hs hc⟩
  have hm : Converges (fun j => plane h i (he j) t) L (v₀ x ≫ marks k) := by
    change t ∈ locus h i l u r he (v₀ x ≫ marks k)
    rw [hk']
    trivial
  exact ho k ((stationary h i l u hx.1 hu r he ht' hw').unique pr hm)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
