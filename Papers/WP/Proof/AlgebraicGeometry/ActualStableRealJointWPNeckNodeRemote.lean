import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckThinFilter

/-! An ordinary limit is infinitely far from a node in every dominating marked surface. -/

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
variable {g' n' : ℕ} (h' : 2 < 2 * g' + n')
    (s : I → BorderedWP.MarkedRepresentation (actualWPPeripheral g' n' h') 0)
    (Y : I → Physical.Object g' n')
    [∀ j, Smooth (Y j).prestable.projection] (e : ∀ j, UniformizedBy h' (Y j) (s j))
local notation "π₀" j:max => OrbitSurface.projection (Δ(s j))
variable (R : I → ℍ → ℍ)
    (hr : ∀ j, ∀ z w, dist (R j z) (R j w) ≤ dist z w)
    (ha : ∀ j, ∀ z w, OrbitSurface.projection (linearGroup (markedImage (s j))) z =
        OrbitSurface.projection (linearGroup (markedImage (s j))) w →
      plane h i (he j) (R j z) = plane h i (he j) (R j w))

include hx hu hr ha in
theorem node_remote {z w : I → ℍ} {p q : Point X₀} (hp : p O ∉ (pr).smoothLocus)
    (hq : q O ∈ (pr).smoothLocus)
    (hc : Converges (fun j => plane h i (he j) (R j (z j))) L p)
    (hd : Converges (fun j => plane h i (he j) (R j (w j))) L q)
    (D : ℝ) : ∀ᶠ j in L, D ≤ dist ((π₀ j) (z j)) ((π₀ j) (w j)) := by
  by_contra hn
  have hv : ∀ᶠ j in L, dist ((π₀ j) (z j)) ((π₀ j) (w j)) ≤ D :=
    (Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)).mono
      (fun _ hj => (lt_of_not_ge hj).le)
  choose d hδ using fun j => OrbitSurface.exists_dist_projection_eq (Δ(s j)) (z j) (w j)
  have hb : ∀ᶠ j in L, dist (R j (z j)) (R j (d j • w j)) ≤ D :=
    hv.mono fun j hj => (hr j _ _).trans ((hδ j).symm.trans_le hj)
  have hm := node_spread h i l u hx hu r he hp hc hb
  have hf (j : I) : plane h i (he j) (R j (d j • w j)) = plane h i (he j) (R j (w j)) :=
    ha j _ _ (OrbitSurface.projection_smul _ _ _)
  simp only [hf] at hm
  exact hp ((hm.unique pr hd).symm ▸ hq)

include hx hu hr e in
theorem fixed_scale {z w : I → ℍ} {p : Point X₀} (hp : p O ∉ (pr).smoothLocus)
    (hc : Converges (fun j => plane h i (he j) (R j (z j))) L p)
    (hd : ∀ D : ℝ, ∀ᶠ j in L, D ≤ dist ((π₀ j) (z j)) ((π₀ j) (w j)))
    {a : ℝ} (ha : 0 < a) :
    ∃ (v : I → ℍ) (d : ∀ j, Δ(s j)),
      Converges (fun j => plane h i (he j) (R j (v j))) L p ∧
      ∀ᶠ j in L, basicMotion (Δ(s j)) (d j) ∧ dist (v j) (d j • v j) < 2 * a := by
  obtain ⟨D,hD⟩ := uniform_steps h' ha
  choose! v hv d hd' hd'' using fun j hj => hD (s j) (Y j) _ (e j) (z j) (w j) hj
  refine ⟨v,d,node_spread h i l u hx hu r he hp hc (D := D) ?_,?_⟩
  · exact (hd D).mono fun j hj => (hr j _ _).trans (hv j hj)
  exact (hd D).mono fun j hj => ⟨hd' j hj,hd'' j hj⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
