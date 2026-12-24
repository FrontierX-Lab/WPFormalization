import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableDisk

/-! Germs of limiting maps on the original uniformizing planes. -/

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
local notation "F" j:max => (plane h i (he j))

local notation "H" j:max => (whole h i (he j))
local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))

include hx hu in
theorem plane_germ (z : I → ℍ) :
    ∃ a : ℂ → Point X₀, ∀ᶠ w in 𝓝 0,
      Plot a w ∧ a w ≫ pr = v₀ x ∧
      Converges (fun t : I × ℂ => (disk z t.1) t.2) (L ×ˢ 𝓝 w) (a w) ∧
      ∀ᶠ t in L ×ˢ 𝓝 w, Plot (disk z t.1) t.2 ∧ Brody.Ordinary base ((disk z t.1) t.2) := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  let _ : IsClosedImmersion (v₀ x) := isClosedImmersion_of_comp_eq_id κ₀ _
    ((domains h i).coordinates.ground_eq hx)
  apply compact_disk base κ₀ l h (near_base h i l u hx hu) (fun j => disk z j)
  filter_upwards [near_ground h i l u hx hu] with j hj w hw
  refine ⟨plane_plot h i (he j) _ hw,?_,plane_base h i (he j) _,plane_ordinary h i (he j) _⟩
  rw [← Category.assoc,plane_base,hj]

theorem read_germ (z : I → ℍ) {w : ℂ} {a : Point X₀}
    (ha : Converges (fun t : I × ℂ => (disk z t.1) t.2) (L ×ˢ 𝓝 w) a)
    {K : Type} {k : Filter K} {j : K → I} {y : K → ℍ}
    (hj : Tendsto j k L) (hy : Tendsto (fun b => reduce (z (j b)) (y b)) k (𝓝 w)) :
    Converges (fun b => plane h i (he (j b)) (y b)) k a := by
  have ht := ha.along (hj.prodMk hy)
  dsimp only at ht
  simpa only [recenter_reduce] using ht

include hx hu in
theorem plane_near (z : I → ℍ) :
    ∃ p : Point X₀, Converges F₂
      ((L).comap Prod.fst ⊓ (𝓝 (0 : ℝ)).comap (fun t : I × ℍ => dist (z t.1) t.2)) p := by
  obtain ⟨a,ha⟩ := plane_germ h i l u hx hu r he z
  refine ⟨a 0,read_germ h i l u r he z (j := Prod.fst) (y := Prod.snd) ha.self_of_nhds.2.2.1 ?_
    (reduce_limit ?_)⟩
  · exact tendsto_comap.mono_left inf_le_left
  · exact tendsto_comap.mono_left inf_le_right

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
