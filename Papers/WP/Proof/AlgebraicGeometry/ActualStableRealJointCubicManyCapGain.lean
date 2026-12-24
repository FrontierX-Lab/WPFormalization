import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapTail
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapWeighted

/-! The first length derivative of the simultaneous compact corner difference. -/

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


set_option synthInstance.maxHeartbeats 160000 in
-- Instantiate the graded cohomology ring of the canonical atlas.
set_option maxHeartbeats 1500000 in
-- The right hand side also uses the intermediate quotient on the smaller charts.
theorem gain (e : Fin (m + 1) ↪ Fin n)
    (ε : Fin (m + 1) → ℝ) (z : Fin m → ℝ) (L : Fin n → ℝ) (hL : L (e 0) = 0) (x : ℝ) :
    HasDerivAt (fun y =>
       (bundle hr e ε (Fin.cons (α := fun _ => ℝ) 0 z)).mass L -
       (bundle hr e ε (Fin.cons (α := fun _ => ℝ) (y ^ 2 / 2) z)).mass L)
       (x * (bundle hr (rest e) (tail ε) z).mass (update L (e 0) x)) x := by
  have he (r : ℝ) :
      (bundle hr e ε (Fin.cons (α := fun _ => ℝ) 0 z)).mass L -
      (bundle hr e ε (Fin.cons (α := fun _ => ℝ) r z)).mass L =
      sourceMass (more hr m) (old m) (term hr (rest e) (tail ε) z) L (old m (e 0)) 0 -
      sourceMass (more hr m) (old m) (term hr (rest e) (tail ε) z) L (old m (e 0)) r := by
    rw [mass_cons,mass_cons]
    cases m with
    | zero =>
      refine tag_delta (more hr 0) (old 0) L (old 0 (e 0)) _ _ ?_ r
      simp only [residual,Finset.univ_eq_empty,Finset.sum_empty,term,map_zero]
    | succ m =>
      have hc := cap_rest (more hr m) e ε z
      rw [← lift_term (more hr m)] at hc
      have hs := tag_delta (stable_succ (more hr m)) (old (m + 1)) L
        (old (m + 1) (e 0)) _ _ hc r
      simp only [term,residual]
      exact hs
  simp_rw [he]
  exact tail_gain hr e ε z L hL x


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
