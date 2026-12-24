import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPlotShort
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDeletePositive
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkBall

/-! Near a collision every marking realizes arbitrarily short positive waists. -/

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

theorem collision_short {x : V} (hx : c₁ x ∈ (Q i).coordinates.domain) (t : Fin n)
    (hz : (Drop.sectionAt h t).coord i x = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ (hs : Smooth (Y₁(c₁ y)).prestable.projection) (ρ : Raw),
      @UniformizedBy g (n + 1) h₁ (Y₁(c₁ y)) hs ρ →
      ∃ a b : β, 0 < physicalLength (ρ.val.hom ((b₀ b t) * (a₀ a))) ∧
        physicalLength (ρ.val.hom ((b₀ b t) * (a₀ a))) < ε := by
  let S := 2 * Real.pi / ε + 1
  have hS : 0 < S := by unfold S; positivity
  have ht : 2 * Real.pi / S < ε := by
    rw [div_lt_iff₀ hS,mul_comm ε S,← div_lt_iff₀ hε]
    exact lt_add_one _
  let A := Real.exp (S * Real.pi) + 2
  have ha : 2 < A := lt_add_of_pos_left _ (Real.exp_pos _)
  have hz' : (Drop.sectionAt h t).coord i ((c₁).symm (c₁ x)) = 0 := by
    rwa [ContinuousLinearEquiv.symm_apply_apply]
  have hk := Drop.collision_ball h i hx t hz' A ha
  have ho := (Q i).coordinates.isOpen.eventually_mem hx
  filter_upwards [(c₁).continuous.continuousAt.eventually (hk.and ho)] with y hy
  intro hs ρ e
  obtain ⟨r,p,d,hp,hi,hj,he,hd,hr,hf⟩ := hy.1 hs
  obtain ⟨a,b,hle⟩ := plot_short h₁ ρ hS 0 t.succ e p hp hi d hj he hd hr hf
  refine ⟨a,b,?_,hle.trans_lt ht⟩
  let B := (F).fixed i hy.2 (𝟙 _)
  let _ : Smooth B.source.prestable.projection := hs
  let _ := smooth_contract_iso h B
  let _ : Smooth (Y₀(m₀ (c₁ y))).prestable.projection := by
    have hm : (Y₀(m₀ (c₁ y))).prestable.projection =
        inv B.contract ≫ B.source.prestable.projection := by
      rw [← B.over_base,IsIso.inv_hom_id_assoc]
    rw [hm]
    infer_instance
  exact Deletion.positive h B e 0 t.succ (Fin.succ_ne_zero t).symm (a₀ a) (b₀ b t)
    ⟨a,Or.inl rfl⟩ ⟨b,Or.inl rfl⟩


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
