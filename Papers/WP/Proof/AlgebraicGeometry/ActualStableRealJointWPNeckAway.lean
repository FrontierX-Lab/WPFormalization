import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckExists

/-! Local uniform positive separation for all waist words away from their collision divisor. -/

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

local notation "a₀" a:max => a * PeripheralSystem.generator P₁ 0 * a⁻¹
local notation "b₀" b:max t:max => b * PeripheralSystem.generator P₁ (Fin.succ t) * b⁻¹

theorem away_positive {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain) (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i x ≠ 0) :
    ∃ ε > 0, ∀ᶠ y in 𝓝 x, ∀ (hs : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw),
      @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs ρ →
      ∀ {a b : β}, pslConjugateOrInverse ((P₁).generator 0) a →
        pslConjugateOrInverse ((P₁).generator t.succ) b →
        ε ≤ physicalLength (ρ.val.hom (b * a)) := by
  classical
  by_contra! hbad
  have ho := (c₁).continuous.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem hx)
  have step (ε : ℝ) (hε : 0 < ε) :
      ∃ (y : V) (hs : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw)
        (_ : @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs ρ) (a b : β),
        pslConjugateOrInverse ((P₁).generator 0) a ∧
        pslConjugateOrInverse ((P₁).generator t.succ) b ∧
        c₁ y ∈ (Q i).coordinates.domain ∧ dist y x < ε ∧
        0 < physicalLength (ρ.val.hom (b * a)) ∧ physicalLength (ρ.val.hom (b * a)) < ε := by
    obtain ⟨y,⟨hs,ρ,e,a,b,ha,hb,hd⟩,hy,hy'⟩ :=
      ((hbad ε hε).and_eventually (ho.and (ball_mem_nhds x hε))).exists
    refine ⟨y,hs,ρ,e,a,b,ha,hb,hy,mem_ball.mp hy',?_,hd⟩
    let B := (F).fixed i hy (𝟙 _)
    let _ : Smooth B.source.prestable.projection := hs
    let _ := smooth_contract_iso h B
    let _ : Smooth (Y₀(m₀ (c₁ y))).prestable.projection := by
      have hm : (Y₀(m₀ (c₁ y))).prestable.projection =
          inv B.contract ≫ B.source.prestable.projection := by
        rw [← B.over_base,IsIso.inv_hom_id_assoc]
      rw [hm]
      infer_instance
    exact Deletion.positive h B e 0 t.succ (Fin.succ_ne_zero t).symm a b ha hb
  let δ (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  choose u hs r e a b hw using fun j => step (δ j) (by unfold δ; positivity)
  let l := Ultrafilter.of (atTop : Filter ℕ)
  have hd : Tendsto δ l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left (Ultrafilter.of_le _)
  have hu : Tendsto u l (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun _ => dist_nonneg) (fun j => (hw j).2.2.2.1.le))
  let _ := hs
  refine hz (short_collision h i l u hx hu (fun j => (hw j).2.2.1) t r e a b (fun j => (hw j).1)
    (fun j => (hw j).2.1) (fun j => (hw j).2.2.2.2.1) ?_)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
    (fun j => (hw j).2.2.2.2.1.le) (fun j => (hw j).2.2.2.2.2.le)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
