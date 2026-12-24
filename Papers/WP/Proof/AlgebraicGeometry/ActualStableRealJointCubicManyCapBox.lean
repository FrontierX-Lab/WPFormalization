import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapGain

/-! Simultaneous compact corner formula for any finite injection of labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap
variable {m : ℕ}

open Drop Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing
open Collision (stable_succ)
attribute [local instance] finiteType
variable {p : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "Y₁" => realDiagram (arrows hr)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "W" => promote (inside hr)
local notation "d₀" => WP.dimension g n
local notation "d₁" => WP.dimension g (n + 1)
local notation "IC" => OpenSmoothChartArrows.integrateEven Y₁ d₁
  (FiniteCover.pair (arrows hr) (cover hr))

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

open Function Sweep WP.Analysis.DifferentialPolynomials

theorem joint_box (e : Fin m ↪ Fin n) (ε R : Fin m → ℝ)
    (L : Fin n → ℝ) (hz : ∀ i, L (e i) = 0) :
    boxIntegral (boundaryValue g n) (labels e R) L =
      corners R (fun z => (bundle hr e ε z).mass L) := by
  induction m generalizing L with
  | zero =>
    rw [labels,List.ofFn_zero,corners]
    exact (mass_start hr L).symm
  | succ m ih =>
    rw [labels_succ,corners]
    have hc : Continuous (fun x : ℝ => x * boxIntegral (boundaryValue g n)
        (labels (rest e) (tail R)) (update L (e 0) x)) :=
      continuous_id.mul ((box_cont
        (show Continuous (boundaryValue g n) by unfold boundaryValue; fun_prop)
        _).comp ((cont_update (e 0)).comp (continuous_const.prodMk continuous_id)))
    let f : ℝ → (Fin m → ℝ) → ℝ := fun x z =>
      (bundle hr e ε (Fin.cons (α := fun _ => ℝ) 0 z)).mass L -
      (bundle hr e ε (Fin.cons (α := fun _ => ℝ) (x ^ 2 / 2) z)).mass L
    have hf (x : ℝ) :
        HasDerivAt (fun y => corners (tail R) (f y))
          (x * boxIntegral (boundaryValue g n) (labels (rest e) (tail R))
            (update L (e 0) x)) x := by
      have h (i : Fin m) : update L (e 0) x (rest e i) = 0 := by
        change update L (e 0) x (e i.succ) = 0
        rw [update_of_ne (e.injective.ne (Fin.succ_ne_zero i)),hz]
      rw [ih (rest e) (tail ε) (tail R) _ h]
      exact corners_deriv _ f _ x (fun z => gain hr e ε z L (hz 0) x)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hf x) (hc.intervalIntegrable 0 (R 0))
    have hf₀ : f 0 = fun _ => 0 := by
      funext z
      simp [f]
    rw [hf₀,corners_zero,sub_zero] at he
    exact he

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
