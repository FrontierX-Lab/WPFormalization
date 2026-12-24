import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferOpen

/-! The two-pair integral as four top powers of the same compact class pencil. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

open Drop Physical OpenSmoothChartArrows MeasureTheory WP.External
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "R₁" => comparisons hr₁
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "Z₁" => realDiagram R₁
local notation "V₀" => cover hr
local notation "T₀" => markedProjection hr
local notation "d₀" => WP.dimension g (n + 1)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open WP.External.TopPairing
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "A₁" => Cutoffs.connection (FiniteCover.cutoffs (fullCover hr)) (R₁)

open Function Sweep WP.Analysis.DifferentialPolynomials
local notation "Z" => (0 : Fin n → ℝ)
local notation "Z₁" => (0 : Fin (n + 1) → ℝ)

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
def double (i j : Fin n) (ε R S : ℝ) :=
  profile hr₁ i.succ (correction hr j ε (S ^ 2 / 2)) (R ^ 2 / 2)

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem derivative {i j : Fin n} (h : i ≠ j) (ε S x : ℝ) :
    HasDerivAt (fun R => double hr i j ε R S)
      (-(x * capVolume hr j (update Z i x) (S ^ 2 / 2))) x := by
  have h₁ : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
    convert ((hasDerivAt_id' x).pow 2).div_const 2 using 1
    norm_num
  have hd := (profile_deriv hr₁ i.succ (correction hr j ε (S ^ 2 / 2))
    (x ^ 2 / 2)).comp x h₁
  rw [read_at hr h,neg_mul,mul_comm] at hd
  exact hd

theorem cont {i j : Fin n} (h : i ≠ j) (S : ℝ) :
    Continuous (fun x => x * capVolume hr j (update Z i x) (S ^ 2 / 2)) := by
  have ha : Continuous (fun x : ℝ => boundaryValue g (n + 1) (update Z₁ i.succ x)) :=
    (show Continuous (boundaryValue g (n + 1)) by unfold boundaryValue; fun_prop).comp
      ((cont_update i.succ).comp (continuous_const.prodMk continuous_id))
  have hb : Continuous (fun x : ℝ => boxIntegral (boundaryValue g n) [(j,S)] (update Z i x)) :=
    (box_cont (show Continuous (boundaryValue g n) by unfold boundaryValue; fun_prop)
      [(j,S)]).comp ((cont_update i).comp (continuous_const.prodMk continuous_id))
  apply continuous_id.mul
  simp_rw [cap_length_integral,TwoCaps.opened i j h]
  exact ha.sub hb

theorem difference {i j : Fin n} (h : i ≠ j) (ε R S : ℝ) :
    double hr i j ε R S - double hr i j ε 0 S =
      TwoCaps.both hr i j R S - TwoCaps.both hr i j 0 S := by
  have hc := (cont hr h S).neg
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => derivative hr h ε S x) (hc.intervalIntegrable 0 R)
  rw [intervalIntegral.integral_neg] at he
  rw [← he,TwoCaps.zero_left,TwoCaps.both]
  ring

theorem algebraic_box {i j : Fin n} (h : i ≠ j) (ε R S : ℝ) :
    boxIntegral (boundaryValue g n) [(i,R),(j,S)] 0 =
      double hr i j ε R S - double hr i j ε 0 S -
        (double hr i j ε R 0 - double hr i j ε 0 0) := by
  rw [TwoCaps.corner hr i j R S h,difference hr h,difference hr h,
    TwoCaps.zero_right hr i j R h,TwoCaps.zero_left,TwoCaps.zero_left,TwoCaps.zero]
  ring

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
