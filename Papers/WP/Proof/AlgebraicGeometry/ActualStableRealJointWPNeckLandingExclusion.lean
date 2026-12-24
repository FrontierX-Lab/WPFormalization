import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSmallMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLandingWindow

/-! No short turn can reach the boundary of a compact chart support in the smooth landing region. -/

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

theorem compact_exclusion {X : Type} [TopologicalSpace X] {x : X} {K : Set X}
    (hK : IsCompact K) (R : X → X → Prop)
    (h : ∀ {ι : Type} (f : Ultrafilter ι) (u v : ι → X) (y : X), y ∈ K →
      Tendsto u (f : Filter ι) (𝓝 x) → Tendsto v (f : Filter ι) (𝓝 y) →
      (∀ a, v a ∈ K) → (∀ a, R (u a) (v a)) → False) :
    ∀ᶠ a in 𝓝 x, ∀ b ∈ K, ¬ R a b := by
  by_contra hn
  have hh : ∃ᶠ a in 𝓝 x, ∃ b ∈ K, R a b := by
    intro h'
    exact hn (h'.mono fun _ ha b hb hr => ha ⟨b,hb,hr⟩)
  let S := {a : X | ∃ b ∈ K, R a b}
  let u : S → X := Subtype.val
  have : (comap u (𝓝 x)).NeBot := comap_neBot_iff_frequently.mpr (by
    rw [show range u = S from Subtype.range_coe]
    exact hh)
  let f := Ultrafilter.of (comap u (𝓝 x))
  have hu : Tendsto u (f : Filter S) (𝓝 x) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  choose v hv hv' using fun a : S => a.property
  obtain ⟨y,hy,hy'⟩ := hK.ultrafilter_le_nhds' (f.map v)
    (show ∀ᶠ a in (f : Filter S), v a ∈ K from Eventually.of_forall hv)
  exact h f u v y hy hu hy' hv hv'

include he hk ht in
theorem landing_exclusion (hs : 2 < 2 * g + (n + 1 - 2)) {x : V₁} (hx : x ∈ U₁)
    (t : Fin n) (hx₀ : (Drop.sectionAt h t).coord i ((c₁).symm x) = 0)
    [Smooth (Y₀(m₀ x)).prestable.projection] {K : Set V₁} (hK : IsCompact K)
    (hU : ∀ y ∈ K, y ∈ U₁ ∧ Smooth (Y₀(m₀ y)).prestable.projection)
    {A : Set (Q).Orbits} (hA : A ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩)) :
    ∀ᶠ a in 𝓝 x, ∀ b ∈ K, ¬ (∃ (_ : a ∈ U₁) (hb : b ∈ U₁),
      (Q).orbit ⟨i,b,hb⟩ ∉ interior A ∧
      ∃ (_ : Smooth (Y₁(a)).prestable.projection) (_ : Smooth (Y₁(b)).prestable.projection)
        (p q : Raw), UniformizedBy h₁ (Y₁(a)) p ∧ UniformizedBy h₁ (Y₁(b)) q ∧
        pairMoment 0 t.succ (toModuli (κ p)) < turnRadius ^ 2 / 2 ∧
        ∃ r : ℝ, toModuli (κ q) =
          forgetMarking (P₁) 0 (pairTurn h₁ 0 t.succ r (toMarkedClass (κ p)))) := by
  apply compact_exclusion hK
  intro ι f u v y hy hu hv _ hr
  choose ha hb hn hs' ht' p q hp hq hc ha' using hr
  let _ := hs'
  let _ := ht'
  have h' := hU y hy
  let _ := h'.2
  have hm (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ a in (f : Filter ι), pairMoment 0 t.succ (toModuli (κ (p a))) < ε := by
    filter_upwards [hu.eventually (small_moment h i s he κ hk hs hx t hx₀ ε hε)] with a h'
    exact h' (hs' a) (p a) (hp a)
  have h₀ := landing_equal h i f s he κ hk T ht hs u v hx h'.1 hu hv ha hb t hx₀
    p q hp hq hc hm ha'
  rw [h₀] at hA
  obtain ⟨j,hj⟩ := (hv.eventually (orbit_near h i h'.1 (interior_mem_nhds.mpr hA))).exists
  exact hn j (hj (hb j))


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
