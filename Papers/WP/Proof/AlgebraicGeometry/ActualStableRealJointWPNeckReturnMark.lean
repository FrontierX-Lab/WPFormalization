import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReturnPath
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckBoundedNode
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLimitMark

/-! Bounded hyperbolic distance preserves convergence to a marking. -/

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

local notation "H" j:max => (whole h i (he j))
local notation "F₂" => (fun t : I × ℍ => plane h i (he (Prod.fst t)) (Prod.snd t))
local notation "disk" a:max j:max => (fun w : ℂ => plane h i (he j) (recenter (a j) w))


open IsManifold
variable (S : I → SL(2, ℝ))
local notation "germ" a:max j:max => (fun w : ℂ => plane h i (he j) (S j • recenter a w))



include hx hu in
theorem shifted_mark_connected (p : Point X₀) (k : Fin n) (hp : p = v₀ x ≫ marks k) :
    IsClopen (shifted_locus h i l u r he S p) := by
  let A := shifted_locus h i l u r he S p
  constructor
  · change IsClosed A
    suffices hc : closure A ⊆ A from
      (subset_antisymm hc subset_closure) ▸ (isClosed_closure (s := A))
    intro z hz
    obtain ⟨a,ha⟩ := shifted_germ h i l u hx hu r he S z
    have h₀ : a 0 = p := by
      apply closed_germ pr a ha.self_of_nhds.1 p z A hz
      filter_upwards [ha] with w hw h'
      exact (shifted_read h i l u r he S (z := z) (w := w) hw.2.2.1).unique pr h'
    have ht := shifted_read h i l u r he S (z := z) (w := 0) ha.self_of_nhds.2.2.1
    rw [recenter_zero,h₀] at ht
    exact ht
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨a,ha⟩ := shifted_germ h i l u hx hu r he S z
  have ht := shifted_read h i l u r he S (z := z) (w := 0) ha.self_of_nhds.2.2.1
  rw [recenter_zero] at ht
  have h₀ := ht.unique pr hz
  have he' := collapse_mark base (v₀ x) l a (fun j => germ z j) 0 k (h₀.trans hp) ha
  refine ((reduce_near z).eventually (ha.and he')).mono ?_
  intro y hy
  have h₁ := shifted_read h i l u r he S (z := z) (w := reduce z y) hy.1.2.2.1
  rw [recenter_reduce,hy.2,h₀] at h₁
  exact h₁


include hx hu in
theorem mark_spread {z w : I → ℍ} {p : Point X₀} (k : Fin n) (hp : p = v₀ x ≫ marks k)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    {D : ℝ} (hb : ∀ᶠ j in L, dist (z j) (w j) ≤ D) :
    Converges (fun j => plane h i (he j) (w j)) L p := by
  obtain ⟨b,hb'⟩ := compact_shift l z w hb
  refine nearby_node h i l u hx hu r he (fun j => (z j).toSL2R • b) w ?_ hb'
  let T (j : I) := (z j).toSL2R
  have hh : UpperHalfPlane.I ∈ shifted_locus h i l u r he T p := by
    change Converges (fun j => plane h i (he j) ((z j).toSL2R • UpperHalfPlane.I)) L p
    simpa only [UpperHalfPlane.toSL2R_smul_I] using hc
  change b ∈ shifted_locus h i l u r he T p
  rw [(shifted_mark_connected h i l u hx hu r he T p k hp).eq_univ ⟨_,hh⟩]
  trivial

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
