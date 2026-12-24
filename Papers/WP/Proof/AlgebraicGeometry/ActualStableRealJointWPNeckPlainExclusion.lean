import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingPlain

/-! Non-escape across a boundary disjoint from every gluing of the limiting components. -/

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

open Metric
open Forget Forget.Fibre Collision Clutch.Contract IsManifold
local notation "k₀" => Spec (CommRingCat.of ℂ)

open Brody

open Tail Fibre.Position SepTree.Cutting
variable {g n : ℕ} (h : 2 < 2 * g + n) (i : Index (families (stable_succ h)))
local notation "h₁" => stable_succ h
local notation "F" => Drop.forget h
local notation "Q" => Drop.source h
local notation "P" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve Q i x
local notation "Y₀" y:max => Pieces.curve P idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P idx)) y
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "P₀" => actualWPPeripheral g n h
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Old" => BorderedWP.MarkedRepresentation P₀ 0
local notation "Δ" s:max => linearGroup (BorderedWP.markedImage s)
local notation "op" s:max => oldPoint (Δ s) ∘ OrbitSurface.projection (Δ s)
local notation "SL₂" => SL(2, ℝ)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis Developing
attribute [local instance] PointedPrestableFamily.proper

local notation "V₁" => Model (WP.dimension g (n + 1))
local notation "V₀" => Model (WP.dimension g n)
local notation "U₁" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "m₁" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)

local notation "V" => RealModel (WP.dimension g n)
local notation "dom" => LocalChart.domain (FramedChart.coordinates (P idx))
variable {I : Type} (l : Ultrafilter I)
local notation "H₀" => (l : Filter I)

open Physical Physical.Surgery ShortExit WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ h)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ h)).generator i)))
    (κ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ h)) 0)
    (hk : ∀ w b, (κ w).val.hom b = reflectingPSL (w.val.hom (s b)))

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable (T : ℍ ≃ₜ ℍ) (ht : ∀ (a : Deck (actualWPReference g (n + 1) (stable_succ h)).val) z,
    T ((a : PSL2) • z) = (s a : PSL2) • T z)


local notation "X₁" => BorderedWP.MarkedClass P₁ 0
open Origin

include he hk ht in
theorem landing_plain_exclusion (hs : 2 < 2 * g + (n + 1 - 2)) {x : V₁} (hx : x ∈ U₁)
    (t : Fin n) (hx₀ : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0)
    {K : Set V₁} (hK : IsCompact K)
    (hU : K ⊆ U₁)
    {A : Set (Q).Orbits} (hA : IsClosed A)
    (hB : ∀ (y : V₁) (hy : y ∈ U₁), SamePlain (Y₁(x)) (Y₁(y)) →
      (Q).orbit ⟨i, y, hy⟩ ∈ A → (Q).orbit ⟨i, y, hy⟩ ∈ interior A) :
    ∀ᶠ a in 𝓝 x, ∀ b ∈ K, ¬ (∃ (_ : a ∈ U₁) (hb : b ∈ U₁),
      (Q).orbit ⟨i,b,hb⟩ ∈ A ∧ (Q).orbit ⟨i,b,hb⟩ ∉ interior A ∧
      ∃ (_ : Smooth (Y₁(a)).prestable.projection) (_ : Smooth (Y₁(b)).prestable.projection)
        (p q : Raw), UniformizedBy h₁ (Y₁(a)) p ∧ UniformizedBy h₁ (Y₁(b)) q ∧
        pairMoment 0 t.succ (toModuli (κ p)) < turnRadius ^ 2 / 2 ∧
        ∃ r : ℝ, toModuli (κ q) =
          forgetMarking (P₁) 0 (pairTurn h₁ 0 t.succ r (toMarkedClass (κ p)))) := by
  apply compact_exclusion hK
  intro ι f u v y hy hu hv _ hr
  choose _ha hb hmem hn hs' ht' p q hp hq hc ha' using hr
  let _ := hs'
  let _ := ht'
  have h' := hU hy
  have hm (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ a in (f : Filter ι), pairMoment 0 t.succ (toModuli (κ (p a))) < ε := by
    filter_upwards [hu.eventually (small_moment h i s he κ hk hs hx t hx₀ ε hε)] with a h'
    exact h' (hs' a) (p a) (hp a)
  have h₀ := landing_plain h i f s he κ hk T ht hs u v hx h' hu hv t p q hp hq hc hm ha'
  have h₁' : (Q).orbit ⟨i,y,h'⟩ ∈ A := by
    by_contra hn'
    obtain ⟨j,hj⟩ := (hv.eventually (orbit_near h i h'
      (hA.isOpen_compl.mem_nhds hn'))).exists
    exact hj (hb j) (hmem j)
  obtain ⟨j,hj⟩ := (hv.eventually (orbit_near h i h'
    (isOpen_interior.mem_nhds (hB y h' h₀ h₁')))).exists
  exact hn j (hj (hb j))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
