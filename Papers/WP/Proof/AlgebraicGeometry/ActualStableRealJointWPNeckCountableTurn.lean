import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainExclusion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlainWindow

/-! A short twist cannot leave a fixed neighbourhood of a multinodal collision. -/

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


open Surface Surface.Realizable

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Drop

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

local notation "β" => Deck (Subtype.val (R₁))
local notation "Y₁'" y:max => Pieces.curve (domains h₁) i y

theorem turn_near_of_countable {x : V₁} (hstable : 2 < 2 * g + (n + 1 - 2)) (hx : x ∈ U₁) (t :
  Fin n)
    (hz : (sectionAt h t).coord i ((c₁).symm x) = 0)
    (hcount : ∃ S : Set (Physical.Object g (n + 1)), S.Countable ∧
      ∀ D, SamePlain (Y₁(x)) D → ∃ Z ∈ S, Nonempty (D ⟶ Z))
    (W : Set (Q).Orbits) (hW : W ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩))
    (s : MulAut β) (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (he : ∀ i, IsConj ((P₁).generator i)⁻¹ (s ((P₁).generator i)))
    (τ : Raw → Raw) (hτ : ∀ (w : Raw) b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b))) :
    ∀ᶠ y in 𝓝 x, ∀ (_ : y ∈ U₁) (_ : Smooth (Y₁'(y)).prestable.projection) (u : Raw)
      (_ : UniformizedBy h₁ (Y₁'(y)) u) (a : ℝ) (j : Index (families h₁))
      (z : V₁) (hj : z ∈ (Q j).coordinates.domain)
      (_ : Smooth ((domains h₁).curve j z).prestable.projection) (v : Raw)
      (_ : UniformizedBy h₁ ((domains h₁).curve j z) v),
      toModuli (τ v) = forgetMarking (P₁) 0 (pairTurn h₁ 0 t.succ a (toMarkedClass (τ u))) →
        (Q).orbit ⟨j,z,hj⟩ ∈ W := by
  obtain ⟨K,A,hK,hU,hA,hc,hsub,hB,hrep⟩ := plain_window h i hx hcount W hW
  obtain ⟨k,hk,hk',hk''⟩ := reflected_orbit h s he τ hτ T ht hT
  have hd : 0 < turnRadius ^ 2 / 2 := by
    have := turnRadius_pos
    positivity
  filter_upwards [landing_plain_exclusion h i s he τ hτ T ht hstable hx t hz hK hU hc hB,
    small_moment h i s he τ hτ hstable hx t hz _ hd,
    orbit_near h i hx (interior_mem_nhds.mpr hA)]
      with y hno hm hy hy' hy'' u eu a j z hj hj' v ev hv
  let _ : Smooth (Y₁(y)).prestable.projection := hy''
  let _ : Smooth ((Q).curve j z).prestable.projection := hj'
  let m (a : ℝ) := pairTurn h₁ 0 t.succ a (toMarkedClass (τ u))
  have hu : k (m 0) ∈ interior A := by
    unfold m
    rw [pairTurn_zero h₁ hstable (Fin.succ_ne_zero t).symm,
      hk'' _ u rfl,rawPoint_eq h i hy' eu rfl]
    exact hy hy'
  have hh : k (m a) = (Q).orbit ⟨j,z,hj⟩ :=
    (hk'' (m a) v hv).trans (rawPoint_eq h j hj ev rfl)
  rw [← hh]
  apply hsub
  by_contra hn
  have hp : Continuous (k ∘ m) := hk.comp (turn_path h hstable t _)
  obtain ⟨b,hb,hb'⟩ := hit_boundary hp hc hu (t := a) hn
  obtain ⟨w,hw,hw',hf⟩ := hrep _ hb
  obtain ⟨q,hq,hq'⟩ := hk' (m b)
  obtain ⟨hs',eq⟩ := rawPoint_lift h i hw' (hq'.symm.trans hf)
  refine hno w hw ⟨hy',hw',hf ▸ hb,hf ▸ hb',hy'',hs',u,q,eu,eq,hm hy'' u eu,b,?_⟩
  exact congrArg (forgetMarking (P₁) 0) hq

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
