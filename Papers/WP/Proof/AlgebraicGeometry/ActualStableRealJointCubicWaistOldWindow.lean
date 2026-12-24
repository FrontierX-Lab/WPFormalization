import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOld

/-! Uniform recovery of the old marked coordinates for all sufficiently short points. -/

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
local notation "P₀₀" => domains h
local notation "D₀" => Projection.model (stableSystem h) Q i
local notation "L" => ComparisonChart.span (Landing.chart ((F) i))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "c₁" => complexify (WP.dimension g (n + 1))
local notation "c₀" => complexify (WP.dimension g n)
local notation "Y₁" x:max => Pieces.curve (domains h₁) i x
local notation "Y₀" y:max => Pieces.curve P₀₀ idx y
local notation "G₁" => StableMarkedFamilyOver.family (Pieces.family Q i)
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀₀ idx)
local notation "o₁" x:max => LocalChart.point (FramedChart.coordinates (Q i)) x
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀₀ idx)) y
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

local notation "W" => Model (WP.dimension g n)
local notation "E" => W × ℂ
local notation "Germ" => System.FamilyGerm (P := domains h) (j := idx)

variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve}
    {c : Point ((domains h).family ((Drop.forget h).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

def chartIn (H : E → Point X₀) (c : Point X₀ → E) (R : ℝ) (y : V) (p : Point X₀) : Prop :=
  (c p).1 = old y ∧ (c p).2 ∈ ball (0 : ℂ) R ∧ H (c p) = p

theorem old_limit_in_chart {I : Type} (l : Filter I) (u : I → V)
    {x : V} (hv : ∀ j, c₁ (u j) ∈ (Q i).coordinates.domain)
    (t : Fin n) (hH : Germ H c (old x, 0)) (ht : H (old x, 0) = o₀(old x) ≫ mk₀ t)
    (p : I → Point X₁)
    (hp : Converges (fun j => (F).total i (c₁ (u j)) (p j)) l (o₀(old x) ≫ mk₀ t))
    {R : ℝ} (hR : 0 < R) :
    ∀ᶠ j in l, chartIn h i H c R (u j) ((F).total i (c₁ (u j)) (p j)) := by
  obtain ⟨A,hA,f,a,b,ha,hb,he⟩ := hp
  have hg : ∀ᶠ j in l, (a j ≫ f) ≫ pr₀ ≫ ((P₀₀).family idx).ground = 𝟙 _ := by
    filter_upwards [he] with j hj
    rw [hj,← Category.assoc,(F).total_base i (hv j)]
    exact (P₀₀ idx).coordinates.ground_eq ((F).mapsChart i (hv j))
  obtain ⟨hc,hc'⟩ := hH.recovers_limit f ha (hb.trans ht.symm) hg
  have hq := hc.eventually (continuousAt_snd.eventually (isOpen_ball.eventually_mem
    (mem_ball_self hR)))
  filter_upwards [hc',hc.eventually hH.1,hq,he] with j hj hj' hj₁ hj₂
  rw [← hj₂]
  refine ⟨(P₀₀ idx).coordinates.injOn hj'.1 ((F).mapsChart i (hv j)) ?_,hj₁,hj⟩
  rw [← hj'.2,hj,hj₂,(F).total_base i (hv j)]

theorem waist_old_window {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain)
    (t : Fin n) (hH : Germ H c (old x, 0)) (ht : H (old x, 0) = o₀(old x) ≫ mk₀ t)
    {R : ℝ} (hR : 0 < R) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ (hs : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw)
      (e : @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs ρ) (a b : β),
      pslConjugateOrInverse ((P₁).generator 0) a →
      pslConjugateOrInverse ((P₁).generator t.succ) b →
      ∀ z : ℍ, dist z ((lift ρ (b * a)).val • z) < ε →
        chartIn h i H c R y ((F).total i (c₁ y) (plane h₁ i e z)) := by
  classical
  by_contra! hbad
  have ho := (c₁).continuous.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem hx)
  have step (ε : ℝ) (hε : 0 < ε) :
      ∃ (y : V) (hs : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw)
        (e : @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs ρ) (a b : β) (z : ℍ),
        pslConjugateOrInverse ((P₁).generator 0) a ∧
        pslConjugateOrInverse ((P₁).generator t.succ) b ∧
        c₁ y ∈ (Q i).coordinates.domain ∧ dist y x < ε ∧
        dist z ((lift ρ (b * a)).val • z) < ε ∧
        ¬ chartIn h i H c R y ((F).total i (c₁ y) (plane h₁ i e z)) := by
    obtain ⟨y,⟨hs,ρ,e,a,b,ha,hb,z,hd,hc⟩,hy,hy'⟩ :=
      ((hbad ε hε).and_eventually (ho.and (ball_mem_nhds x hε))).exists
    exact ⟨y,hs,ρ,e,a,b,z,ha,hb,hy,mem_ball.mp hy',hd,hc⟩
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  choose u hs r e a b z hw using fun j => step (δ j) (by unfold δ; positivity)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hd : Tendsto δ l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hu : Tendsto u l (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => dist_nonneg) (fun j => (hw j).2.2.2.1.le))
  let _ := hs
  have hv := fun j => (hw j).2.2.1
  have hp := waist_old_converges h i l u hx hu hv t r e a b (fun j => (hw j).1)
    (fun j => (hw j).2.1) z
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd (fun _ => dist_nonneg)
      (fun j => (hw j).2.2.2.2.1.le))
  obtain ⟨j,hj⟩ := (old_limit_in_chart h i l u hv t hH ht _ hp hR).exists
  exact (hw j).2.2.2.2.2 hj

end Realizable
end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
