import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRawSubnet

/-! Continuity of the compactified atlas class in a marked representation. -/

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

open Physical Physical.Surgery WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open Reflection Developing.Mirror WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

theorem rawPoint_continuous : Continuous (rawPoint h) := by
  apply continuous_def.mpr
  intro W hW
  apply isClosed_compl_iff.mp
  apply isClosed_iff_ultrafilter.mpr
  intro r f hf he
  have hr : Tendsto id (f : Filter Raw) (𝓝 r) := hf
  obtain ⟨k,u,x,hx,hu,hh⟩ := raw_subnet h f id
  have hx' := ((Drop.select h).choose k).inside hx
  have hs := no_nodes h₁ k f u hx' hu id hr (hh.mono fun _ hj => hj.2)
  obtain ⟨v,hv,hv'⟩ := smooth_read h₁ k ⟨hx',hs⟩
  have hm : toModuli (v x) = toModuli r := by
    apply moduli_limits h₁ f (hv.tendsto.comp hu) hr
    filter_upwards [hu.eventually hv',hh] with j hj he'
    obtain ⟨_,hh'⟩ := hj
    obtain ⟨_,hk⟩ := he'.2
    exact UniformizedBy.unique h₁ _ _ hh' hk
  intro hn
  let _ : Smooth ((Q).curve k (c₁ x)).prestable.projection := hs
  have hw : W ∈ 𝓝 ((Q).orbit ⟨k, c₁ x, hx⟩) := by
    rw [← rawPoint_eq h k hx hv'.self_of_nhds.choose_spec hm.symm]
    exact hW.mem_nhds hn
  have hz := ((c₁).continuous.tendsto _).comp hu
  have hb : ∀ᶠ r' in (f : Filter Raw), rawPoint h r' ∈ W := by
    filter_upwards [hz.eventually (orbit_near h k hx hw),hh] with j hj he'
    obtain ⟨hy,hm',hk⟩ := he'
    let _ : Smooth ((Q).curve k (c₁ (u j))).prestable.projection := hm'.2
    rw [rawPoint_eq h k hy hk (rfl : toModuli j = _)]
    exact hj hy
  exact (hb.and (show ∀ᶠ j in (f : Filter Raw), rawPoint h j ∉ W from he)).exists.elim
    fun _ hj => hj.2 hj.1

theorem rawPoint_congr {r u : Raw} (he : toModuli r = toModuli u) :
    rawPoint h r = rawPoint h u := by
  obtain ⟨_,e⟩ := (raw_orbit h r).choose_spec
  obtain ⟨_,f⟩ := (raw_orbit h u).choose_spec
  exact ((Q).orbit_eq _ _).mpr (labelled_iso h₁ e f he)

theorem marked_orbit : ∃ k : BorderedWP.MarkedClass (P₁) 0 → (Q).Orbits,
    Continuous k ∧ ∀ r : Raw, k (toMarkedClass r) = rawPoint h r := by
  have hh (r u : Raw) (he : RepresentationConjugate r.val u.val) : rawPoint h r = rawPoint h u :=
    rawPoint_congr h (congrArg (forgetMarking (P₁) 0) (show toMarkedClass r = toMarkedClass u
      from Quot.sound he))
  refine ⟨Quot.lift (rawPoint h) hh, ?_, fun _ => rfl⟩
  exact continuous_quot_lift _ (rawPoint_continuous h)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
