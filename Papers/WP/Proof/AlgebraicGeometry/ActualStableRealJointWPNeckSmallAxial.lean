import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckNodeThin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableNoNodes

/-! Geometric degeneration supplies a pair of genuine lifts, one nodal and one ordinary. -/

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
    (hx : complexify (WP.dimension g n) x ∈ (domains h i).coordinates.domain)
    (hu : Tendsto u (l : Filter I) (𝓝 x))
local notation "L" => (l : Filter I)

variable (r : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
    [∀ j, Smooth ((domains h).curve i (complexify (WP.dimension g n) (u j))).prestable.projection]
    (he : ∀ j, UniformizedBy h ((domains h).curve i (complexify (WP.dimension g n) (u j))) (r j))


local notation "O₀" j:max z:max => plane h i (he j) z
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

include hx hu in
theorem witness_nodes (hn : ¬ Smooth (Y₀(x)).prestable.projection) :
    ∃ (z w : I → ℍ) (p q : Point X₀), p O ∉ (pr).smoothLocus ∧ q O ∈ (pr).smoothLocus ∧
      (∀ t, q ≠ v₀ x ≫ marks t) ∧
      Converges (fun j => plane h i (he j) (z j)) L p ∧
      Converges (fun j => plane h i (he j) (w j)) L q := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  obtain ⟨a,b,p,q,ha,hb,hp,hq,ho,ht⟩ := witnesses base l
    (near_base h i l u hx hu) hn
  obtain ⟨z,_,hz⟩ := cell_value h i l u r he a ha (ht.mono fun _ hj => ⟨hj.1,hj.2.2.1⟩)
  obtain ⟨w,_,hw⟩ := cell_value h i l u r he b hb (ht.mono fun _ hj => ⟨hj.2.1,hj.2.2.2⟩)
  exact ⟨z,w,p,q,hp,hq,ho,hz,hw⟩

def AxialLimit (M : I → Subgroup SL₂) :=
    ∃ (v : ℝ × I → ℍ) (d : ∀ j : ℝ × I, M j.2),
      (∀ᶠ j in l₀, 2 < |Matrix.trace (d j).val.val| ∧
        ∀ c : M j.2, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d j) ∧
      Tendsto (fun j => dist (v j) ((d j : SL₂) • v j)) l₀ (𝓝 0)

include hx hu he in
theorem small_axial (hn : ¬ Smooth (Y₀(x)).prestable.projection) :
    AxialLimit l (fun j => Δ(r j)) := by
  obtain ⟨z,w,p,q,hp,hq,_,hc,hd⟩ := witness_nodes h i l u hx hu r he hn
  have ha (j : I) (a b : ℍ) (hab :
      OrbitSurface.projection (Δ(r j)) a = OrbitSurface.projection (Δ(r j)) b) :
      plane h i (he j) a = plane h i (he j) b := by
    unfold plane
    rw [hab]
  obtain ⟨v,d,hv,hd',ht⟩ := node_thin h i l u hx hu r he h r
    (fun j => Y₀(u j)) he (fun _ => id) (fun _ _ _ => le_rfl) ha
    (z := z) (w := w) hp hq hc hd
  refine ⟨v,d,?_,ht⟩
  by_contra hf
  have hb : ∀ᶠ j in l₀, d j ∈ primitiveParabolics (Δ(r j.2)) :=
    (hd'.and (Ultrafilter.frequently_iff_eventually.mp
      (not_eventually.mp hf))).mono fun _ hj => hj.1.resolve_right hj.2
  let _ : ∀ j : ℝ × I, Smooth (Y₀(u j.2)).prestable.projection := fun _ => inferInstance
  exact not_short_node h i (thinFilter l) (fun j => u j.2) hx (hu.comp (thin_projection l))
    (fun j => r j.2) (fun j => he j.2) v p hp hv d hb ht


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
