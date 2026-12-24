import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableAtlasLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableHurwitz

/-! If one finite representative collapses onto a node, the whole limiting plane collapses. -/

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

theorem closed_germ {X Y : Scheme.{0}} [IsAffine Y] (f : X ⟶ Y) [IsSeparated f]
    (a : ℂ → Point X) (ha : Plot a 0) (p : Point X) (z : ℍ) (A : Set ℍ)
    (hz : z ∈ closure A) (he : ∀ᶠ w in 𝓝 0, recenter z w ∈ A → a w = p) : a 0 = p := by
  obtain ⟨m,hm,hm'⟩ := mem_closure_iff_ultrafilter.mp hz
  have ht : Tendsto (reduce z) (m : Filter ℍ) (𝓝 0) := (reduce_near z).mono_left hm'
  obtain ⟨W,hW,s,b,hb,hb'⟩ := ha
  have hc : Converges a (𝓝 0) (a 0) :=
    ⟨W,hW,s,b,b 0,fun q => (hb.self_of_nhds q).continuousAt,hb'.self_of_nhds,hb'⟩
  apply (hc.along ht).unique f
  obtain ⟨T,hT,t,_,v,hv⟩ := through p
  refine ⟨T,hT,t,fun _ => v,v,fun _ => tendsto_const_nhds,hv,?_⟩
  filter_upwards [ht.eventually he,show ∀ᶠ x in (m : Filter ℍ), x ∈ A from hm] with x hx hx'
  exact hv.trans (hx (by rw [recenter_reduce]; exact hx')).symm

def locus (p : Point X₀) : Set ℍ :=
  {a | Converges (fun j => plane h i (he j) a) L p}

include hx hu in
theorem closed_locus (p : Point X₀) : IsClosed (locus h i l u r he p) := by
  suffices hc : closure (locus h i l u r he p) ⊆ locus h i l u r he p by
    exact (subset_antisymm hc subset_closure) ▸ (isClosed_closure (s := locus h i l u r he p))
  intro z hz
  obtain ⟨a,ha⟩ := plane_germ h i l u hx hu r he (fun _ => z)
  have hc := ha.self_of_nhds
  have h₀ : a 0 = p := by
    apply closed_germ pr a hc.1 p z (locus h i l u r he p) hz
    filter_upwards [ha] with w hw h'
    exact (fixed_germ h i l u r he (a := z) (z := w) hw.2.2.1).unique pr h'
  have ht := fixed_germ h i l u r he (a := z) (z := 0) hc.2.2.1
  rw [recenter_zero,h₀] at ht
  exact ht

include hx hu in
theorem open_locus (p : Point X₀) (hp : p O ∉ (pr).smoothLocus) :
    IsOpen (locus h i l u r he p) := by
  let _ := (domains h i).affine
  let _ := ((domains h).family i).noetherian
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨a,ha⟩ := plane_germ h i l u hx hu r he (fun _ => z)
  have ht := fixed_germ h i l u r he (a := z) (z := 0) ha.self_of_nhds.2.2.1
  rw [recenter_zero] at ht
  have h₀ := ht.unique pr hz
  have he' := collapse base (v₀ x) l a
    (fun j w => plane h i (he j) (recenter z w)) 0 (by rw [h₀]; exact hp) ha
  refine ((reduce_near z).eventually (ha.and he')).mono ?_
  intro y hy
  have h₁ := fixed_germ h i l u r he (a := z) (z := reduce z y) hy.1.2.2.1
  rw [recenter_reduce,hy.2,h₀] at h₁
  exact h₁

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
