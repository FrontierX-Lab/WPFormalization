import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVertical
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCollision
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneGermRecoversLimit

/-! Small displacements of a labelled waist converge to the old marked section. -/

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

local notation "V" => RealModel (WP.dimension g (n + 1))
local notation "oldV" => RealModel (WP.dimension g n)
local notation "M" x:max => ContinuousLinearEquiv.symm c₀ (m₀ (c₁ x))
local notation "β" => Deck (Subtype.val R₁)
local notation "o" => IsLocalRing.closedPoint ℂ

open WP.V5.Local.WeilPetersson
open Axial Axial.AxisClassification Axial.Classification

local notation "X₁" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₁)
local notation "X₀" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "pr₁" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₁)
local notation "pr₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "old" y:max => m₀ (c₁ y)

theorem total_on_span {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain) (v : Point X₁)
    (hv : v ≫ pr₁ = o₁(c₁ x)) (p : Point (L).curve)
    (hp : p ≫ (L).projection = ((F) i).point (c₁ x)) (he : p ≫ (L).toLeft = v ≫ (D₀).c) :
    (F).total i (c₁ x) v = p ≫ (L).toRight := by
  let _ := reduced_piece Q i
  have hb : v ≫ pr₁ = ((F) i).point (c₁ x) ≫ (L).left :=
    hv.trans (((F) i).left _ hx).symm
  rw [Projection.total,dite_eq_left hb]
  congr 1
  apply (L).leftCart.hom_ext
  · exact ((L).leftCart.lift_fst _ _ _).trans he.symm
  exact ((L).leftCart.lift_snd _ _ _).trans hp.symm

theorem waist_old_converges {I : Type} (l : Ultrafilter I) (u : I → V)
    {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain) (hu : Tendsto u (l : Filter I) (𝓝 x))
    (hv : ∀ j, c₁ (u j) ∈ (Q i).coordinates.domain)
    (t : Fin n) (r : I → Raw) [∀ j, Smooth (Y₁(c₁ (u j))).prestable.projection]
    (e : ∀ j, UniformizedBy h₁ (Y₁(c₁ (u j))) (r j)) (a b : I → β)
    (ha : ∀ j, pslConjugateOrInverse ((P₁).generator 0) (a j))
    (hb : ∀ j, pslConjugateOrInverse ((P₁).generator t.succ) (b j)) (z : I → ℍ)
    (hd : Tendsto (fun j => dist (z j) ((lift (r j) (b j * a j)).val • z j))
      (l : Filter I) (𝓝 0)) :
    Converges (fun j => (F).total i (c₁ (u j)) (plane h₁ i (e j) (z j)))
      (l : Filter I) (o₀ (old x) ≫ mk₀ t) := by
  classical
  choose hs s f w d hw using fun j => labelled_image h i _ (hv j) (e j) (z j)
    t (a j) (b j) (ha j) (hb j) (c₀ (M(u j))) (ContinuousLinearEquiv.apply_symm_apply _ _)
  let _ := hs
  have hx' : c₀ (M x) ∈ (P idx).coordinates.domain := by
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact (F).mapsChart i hx
  have hu' := (c₁).continuous.continuousAt.tendsto.comp hu
  have hm := (c₀).symm.continuous.continuousAt.tendsto.comp
    ((((F).analytic i) _ hx).continuousAt.tendsto.comp hu')
  obtain ⟨q,hq⟩ := plane_near h idx l (fun j => M(u j)) hx' hm s f w
  have hq' := centre_limit h idx l (fun j => M(u j)) s f hq
  have he := short_cusp_limit h idx l (fun j => M(u j)) hx' hm s f w q t hq' d
    (Eventually.of_forall fun j => (hw j).1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
      (Eventually.of_forall fun _ => dist_nonneg) (Eventually.of_forall fun j => (hw j).2.1))
  rw [ContinuousLinearEquiv.apply_symm_apply] at he
  rw [he] at hq'
  have hc (j : I) : (F).total i (c₁ (u j)) (plane h₁ i (e j) (z j)) =
      plane h idx (f j) (w j) := by
    obtain ⟨p,hp,hl,hr⟩ := (hw j).2.2
    exact (total_on_span h i (hv j) _ (plane_base h₁ i (e j) (z j)) p hp hl).trans hr
  simp_rw [hc]
  exact hq'

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
