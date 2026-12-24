import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSingleRetained

/-! Every retained degeneration forces a primitive waist outside the active pair. -/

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
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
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

open WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier WP.V5.Local.WeilPetersson
open Axial Axial.Classification
local notation "β" => Deck (Subtype.val R₁)
local notation "C₀" => RealModel (WP.dimension g (n + 1))
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "l₀" => (thinFilter l : Filter (ℝ × I))

theorem other_short {x : V₁} (hx : x ∈ U₁) (hn : ¬ Smooth (Y₀(m₀ x)).prestable.projection)
    (t : Fin n) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ (_ : y ∈ U₁) (_ : Smooth (Y₁(y)).prestable.projection)
      (r : Raw) (_ : UniformizedBy h₁ (Y₁(y)) r),
      ∃ d : β, IsAxial (d : PSL2) ∧ (∀ c : β, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
        physicalLength (r.val.hom d) < ε ∧
        ∀ a b : β, pslConjugateOrInverse ((P₁).generator 0) a →
          pslConjugateOrInverse ((P₁).generator t.succ) b → ¬ pslConjugateOrInverse d (b * a) := by
  let S := {y : V₁ | ∃ (_ : y ∈ U₁) (_ : Smooth (Y₁(y)).prestable.projection)
      (r : Raw), UniformizedBy h₁ (Y₁(y)) r ∧ SinglePairOnly h t ε r}
  suffices hs : ∀ᶠ y in 𝓝 x, y ∉ S by
    filter_upwards [hs] with y hy hv hm r e
    by_contra! hi
    exact hy ⟨hv,hm,r,e,hi⟩
  by_contra! hh
  let u : S → V₁ := Subtype.val
  have : (comap u (𝓝 x)).NeBot := comap_neBot_iff_frequently.mpr (by
    rw [show range u = S from Subtype.range_coe]
    exact hh)
  let f := Ultrafilter.of (comap u (𝓝 x))
  have hu : Tendsto u (f : Filter S) (𝓝 x) :=
    tendsto_comap.mono_left (Ultrafilter.of_le _)
  have good (j : S) : c₁ ((c₁).symm (u j)) ∈ S := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact j.property
  choose hv hm r e hi using good
  let _ := hm
  exact single_only_retained h i f (fun j => (c₁).symm (u j)) (x := (c₁).symm x)
    (by rwa [ContinuousLinearEquiv.apply_symm_apply])
    ((c₁).symm.continuous.continuousAt.tendsto.comp hu) hv t r e
    (by rwa [ContinuousLinearEquiv.apply_symm_apply]) hε hi


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
