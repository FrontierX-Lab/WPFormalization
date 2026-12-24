import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckExcept
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableNode

/-! A shrinking parabolic determines the label of its limiting marked point. -/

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
theorem short_cusp_limit (z : I → ℍ) (p : Point X₀) (t : Fin n)
    (hc : Converges (fun j => plane h i (he j) (z j)) L p)
    (c : ∀ j, Δ(r j))
    (ht : ∀ᶠ j in L, ∃ h' : c j ∈ primitiveParabolics (Δ(r j)),
      newPoint (Δ(r j)) (Quotient.mk (parabolicCuspSetoid (Δ(r j))) ⟨c j, h'⟩) =
        markedCentre (r j) t)
    (hd : Tendsto (fun j => dist (z j) ((c j : SL₂) • z j)) L (𝓝 0)) :
    p = v₀ x ≫ marks t := by
  have hb := ht.mono (fun _ hj => hj.choose)
  have hp : p O ∈ (pr).smoothLocus := by
    by_contra hf
    exact not_short_node h i l u hx hu r he z p hf hc c hb hd
  by_contra hne
  obtain ⟨s,hs⟩ : ∃ s, p = v₀ x ≫ marks s := by
    by_contra! hs
    exact not_short h i l u hx hu r he z p hp hs hc c hb hd
  have hts : t ≠ s := fun h' => hne (h' ▸ hs)
  obtain ⟨W,hW,k,hk,B,h₀,hk',h₁,h₂⟩ := mark_box_except base κ₀ (v₀ x) t s hts
  have hg (a : I → ℍ) : ∀ᶠ j in L, plane h i (he j) (a j) ≫ (p₀) = 𝟙 _ := by
    filter_upwards [near_ground h i l u hx hu] with j hj
    rw [← Category.assoc,plane_base,hj]
  have hn := leaves_box (p₀) k B pr hc (hg z) (fun v hv => hk' v (hv.trans hs))
  obtain ⟨w,hw⟩ := crossing h i l u hx hu r he z c t ht k B h₁ hn
  obtain ⟨x',hx',hc'⟩ := box_limit (p₀) k (B+1) l _ ((hw.mono fun _ hj => hj.2.1).and (hg w))
  have hs : x' O ∈ (pr).smoothLocus := by
    obtain ⟨v,hv,_⟩ := hx'
    exact hv ▸ h₀ v
  have ho : ∀ m, x' ≠ v₀ x ≫ marks m := by
    intro m hm
    have hi : x' ∈ box (p₀) k B := by
      rw [hm]
      apply h₂
      rw [← hm,show B+2 = B+1+1 by ring]
      exact hx'
    obtain ⟨_,hi',hj⟩ := ((box_near (p₀) k B hc' hi).and hw).exists
    exact hj.2.2 hi'
  refine not_short h i l u hx hu r he w x' hs ho hc' c hb ?_
  have hs' := hd.const_mul 2
  rw [mul_zero] at hs'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hs' (Eventually.of_forall fun _ => dist_nonneg)
      (hw.mono fun _ hj => hj.1.le)

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
