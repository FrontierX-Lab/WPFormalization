import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnInvariant
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnExterior

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d

variable {A : RealModel d →L[ℝ] RealModel d}
    {b : RealModel d → RealModel d →L[ℝ] ℝ} {x : RealModel d} {U : Set (RealModel d)}
local notation "Cov" => V →L[ℝ] ℝ


set_option maxHeartbeats 900000 in
-- Compute the derivative of evaluation along the linearized twist and its tangent.
theorem vertical_eq (hb : DifferentiableAt ℝ b x)
    (hi : ∀ t v, b (linearTurn A t x) (linearTurn A t v) = b x v) (v : V) :
    fderiv ℝ b x (A x) v + b x (A v) = 0 := by
  have he (w : V) : linearTurn A 0 w = w := by simp [turn_read]
  have hh : HasFDerivAt b (fderiv ℝ b x) (linearTurn A 0 x) := by
    rw [he]
    exact hb.hasFDerivAt
  have hk := (hh.comp_hasDerivAt 0 (turn_deriv A x)).clm_apply (turn_deriv A v)
  have h₀ : HasDerivAt (fun t => b (linearTurn A t x) (linearTurn A t v)) 0 0 := by
    simp_rw [hi]
    exact hasDerivAt_const _ _
  have ht := hk.unique h₀
  simp only [Function.comp_apply, he] at ht
  exact ht

theorem tangent_eq (hb : DifferentiableAt ℝ b x) {z : ℝ}
    (hn : ∀ᶠ y in 𝓝 x, b y (A y) = z) (v : V) :
    b x (A v) + fderiv ℝ b x v (A x) = 0 := by
  have hh := hb.hasFDerivAt.clm_apply (A.hasFDerivAt (x := x))
  have he : HasFDerivAt (fun y => b y (A y)) 0 x :=
    (hasFDerivAt_const (𝕜 := ℝ) z x).congr_of_eventuallyEq
      (show (fun y => b y (A y)) =ᶠ[𝓝 x] (fun _ => z) from hn)
  exact DFunLike.congr_fun (hh.unique he) v

theorem flat_smooth (hb : ContDiffAt ℝ ∞ b x) : ContDiffAt ℝ ∞ (flat b) x := by
  let L : (Cov) →ₗ[ℝ] Alt d 1 :=
    { toFun := ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)
      map_add' := by intro p q; ext v; rfl
      map_smul' := by intro r p; ext v; rfl }
  exact L.toContinuousLinearMap.contDiff.contDiffAt.comp x hb

theorem horizontal (hb : ContDiffAt ℝ ∞ b x) {z : ℝ}
    (hi : ∀ t v, b (linearTurn A t x) (linearTurn A t v) = b x v)
    (hn : ∀ᶠ y in 𝓝 x, b y (A y) = z) (v : V) :
    extDeriv (flat b) x ![A x,v] = 0 := by
  have hd := hb.differentiableAt (by simp)
  rw [flat_deriv hd ((flat_smooth hb).differentiableAt (by simp))]
  linarith only [vertical_eq hd hi v, tangent_eq hd hn v]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
