import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapRestriction

/-! The four corner difference is the box integral with both actual curvature classes. -/

noncomputable section
set_option autoImplicit false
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

local notation "Y₀" => realDiagram (comparisons hr)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "d₀" => WP.dimension g n
local notation "V₀" => RealModel d₀
local notation "c₀" => complexify d₀
local notation "J₀" => Index (families hr)
local notation "Q₀" => domains hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

theorem powers {B : Type} [CommRing B] {e a b : B} (h : e * a = e * b) (k : ℕ) :
    ∃ z, (a + e) ^ k - a ^ k = e * z ∧ (b + e) ^ k - b ^ k = e * z := by
  induction k with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨z,ha,hb⟩ := ih
    have ht : e * (a + e) ^ k = e * (b + e) ^ k :=
      restrict_pow (by rw [mul_add,mul_add,h]) k
    refine ⟨(a + e) ^ k + a * z,?_,?_⟩
    · rw [pow_succ',pow_succ']
      linear_combination a * ha
    rw [mul_add e,ht,← mul_assoc e,h,pow_succ',pow_succ']
    linear_combination b * hb

theorem norm_diff {B : Type} [CommRing B] [Algebra ℝ B] (I : B →ₗ[ℝ] ℝ)
    {D a b : B} (h : D * a = D * b) (k : ℕ) (r : ℝ) :
    I ((a + r • (-D)) ^ k) / k.factorial - I ((a + (0 : ℝ) • (-D)) ^ k) / k.factorial =
    I ((b + r • (-D)) ^ k) / k.factorial - I ((b + (0 : ℝ) • (-D)) ^ k) / k.factorial := by
  have he : (r • (-D)) * a = (r • (-D)) * b := by
    rw [smul_mul_assoc,smul_mul_assoc,neg_mul,neg_mul,h]
  obtain ⟨z,ha,hb⟩ := powers he k
  rw [zero_smul, add_zero,add_zero,← sub_div,← sub_div,← map_sub,← map_sub,ha,hb]

local notation "IC" => OpenSmoothChartArrows.integrateEven (Y₂) d₂
  (FiniteCover.pair (arrows h₁) (cover h₁))
local notation "LK" => (2 * Real.pi ^ 2) • OpenComplexLineConnection.inEvenRing (sourceLog h₁)

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
def joint (t u : Fin n) (ε R S : ℝ) :=
  IC (((LK + (S ^ 2 / 2) • (-represent h₁ (exchanged hr u ε))) +
    (R ^ 2 / 2) • (-collisionClass h₁ t.succ)) ^ (d₁ + 1)) / (d₁ + 1).factorial

set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem joint_step {t u : Fin n} (htu : t ≠ u) (ε R S : ℝ) :
    joint hr t u ε R S - joint hr t u ε 0 S =
      double hr t u ε R S - double hr t u ε 0 S := by
  have he : collisionClass h₁ t.succ *
      (LK + (S ^ 2 / 2) • (-represent h₁ (exchanged hr u ε))) =
      collisionClass h₁ t.succ * (LK + (M₁).pull (correction hr u ε (S ^ 2 / 2))) := by
    rw [correction,map_smul,map_neg,pull_scalar,map_neg,mul_add,mul_add]
    simp only [mul_smul_comm,mul_neg,restriction hr htu ε ε,upper_class]
  unfold joint double Transfer.profile cutClass
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div]
  exact @norm_diff _ (Y₂).evenCohomologyCommRing (Y₂).evenCohomologyAlgebra
    IC _ _ _ he (d₁ + 1) (R ^ 2 / 2)

open Sweep WP.Analysis.DifferentialPolynomials

theorem joint_box {t u : Fin n} (htu : t ≠ u) (ε R S : ℝ) :
    boxIntegral (boundaryValue g n) [(t,R),(u,S)] 0 =
      joint hr t u ε R S - joint hr t u ε 0 S -
        (joint hr t u ε R 0 - joint hr t u ε 0 0) := by
  rw [algebraic_box hr htu ε R S,joint_step hr htu,joint_step hr htu]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
