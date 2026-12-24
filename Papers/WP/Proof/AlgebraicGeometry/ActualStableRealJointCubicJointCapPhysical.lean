import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapRegular

/-! The joint corner integral uses the actual curvature metric and both compact angular forms. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

open MeasureTheory
local notation "b₂" => Fin (Drop.finite h₁).choose
local notation "R₂" => arrows h₁
local notation "U₂" => cover h₁
local notation "i₂" l:max => ((U₂).piece l).target
local notation "ω₂" l:max => ((U₂).normalized R₂ l).realWeight
local notation "IC" => OpenSmoothChartArrows.integrateEven (Y₂) d₂
  (FiniteCover.pair (arrows h₁) (cover h₁))

open Physical.SmoothCurves Physical.Boundary

def shift (t u : Fin n) (ε δ R S : ℝ) : (Y₂).closedForms 2 :=
  (S ^ 2 / 2) • (-exchanged hr u ε) +
    (R ^ 2 / 2) • (-cotangentForm (localized h₁ t.succ δ))

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem shift_value (t u : Fin n) (ε δ R S : ℝ) :
    IC (represent h₁ (ambientForm h₁ t.succ 0 + shift hr t u ε δ R S) ^ d₂) /
      (d₂).factorial = joint hr t u ε R S := by
  have h₀ : ambientForm h₁ t.succ 0 = (2 * Real.pi ^ 2) • cotangentForm (sourceLog h₁) := by
    simp [ambientForm]
  rw [h₀,shift,map_add,map_add,map_smul,map_smul,map_smul,map_neg,map_neg,localized_class,
    ← add_assoc,joint]
  exact congrArg (fun d : ℕ => IC (((2 * Real.pi ^ 2) • (sourceLog h₁).inEvenRing +
    (S ^ 2 / 2) • (-represent h₁ (exchanged hr u ε)) +
      (R ^ 2 / 2) • (-collisionClass h₁ t.succ)) ^ d) / d.factorial)
    (Collision.dimension_succ h₁)

def sample (N : Scalar h₂ 0) (t u : Fin n) (ε δ R S : ℝ) (l : b₂) (x : V₂) :=
  (ω₂ l) x * liouville (N.metrics.curvature 0 (i₂ l) x +
    (shift hr t u ε δ R S).val.val (i₂ l) x)

theorem chart_value (N : Scalar h₂ 0) (H : Height h₂) (h : BoundedChart h₁ N H)
    (t u : Fin n) (ε δ R S : ℝ) :
    (∀ l, Integrable (sample hr N t u ε δ R S l)) ∧
    (∑ l, ∫ x, sample hr N t u ε δ R S l x) = joint hr t u ε R S := by
  let w := shift hr t u ε δ R S
  have hc (b : b₂) : ContinuousOn (w.val.val (i₂ b))
      ((fullCover h₁).normalized (comparisons h₂) b).realSupport :=
    (w.val.property.1 _).continuousOn.mono (fun _ hx => ((U₂).piece b).inside hx)
  have hl := tendsto_finsetSum Finset.univ fun b _ => (mixed_limit N H _ (h b) _ (hc b)).2
  simp_rw [full_weight] at hl
  refine ⟨fun b => ?_,tendsto_nhds_unique hl ?_⟩
  · have hi := (mixed_limit N H _ (h b) _ (hc b)).1
    simp_rw [full_weight] at hi
    exact hi
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
  rw [← shift_value hr t u ε δ R S, regular_value hr t _ ((N.metrics.gauge 0 H).truncate j)]
  rfl

open Sweep WP.Analysis.DifferentialPolynomials

def corner (N : Scalar h₂ 0) (t u : Fin n) (ε δ R S : ℝ) (l : b₂) (x : V₂) :=
  sample hr N t u ε δ R S l x - sample hr N t u ε δ 0 S l x -
    (sample hr N t u ε δ R 0 l x - sample hr N t u ε δ 0 0 l x)

theorem physical_box (N : Scalar h₂ 0) (H : Height h₂) (h : BoundedChart h₁ N H)
    {t u : Fin n} (htu : t ≠ u) (ε δ R S : ℝ) :
    (∀ l, Integrable (corner hr N t u ε δ R S l)) ∧
    (∑ l, ∫ x, corner hr N t u ε δ R S l x) =
      boxIntegral (boundaryValue g n) [(t,R),(u,S)] 0 := by
  obtain ⟨ha,ea⟩ := chart_value hr N H h t u ε δ R S
  obtain ⟨hb,eb⟩ := chart_value hr N H h t u ε δ 0 S
  obtain ⟨hc,ec⟩ := chart_value hr N H h t u ε δ R 0
  obtain ⟨hd,ed⟩ := chart_value hr N H h t u ε δ 0 0
  have hs (l : b₂) := (ha l).sub (hb l)
  have ht (l : b₂) := (hc l).sub (hd l)
  refine ⟨fun l => (hs l).sub (ht l),?_⟩
  rw [joint_box hr htu ε R S,← ea,← eb,← ec,← ed,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← integral_sub (ha l) (hb l),← integral_sub (hc l) (hd l)]
  exact integral_sub (hs l) (ht l)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
