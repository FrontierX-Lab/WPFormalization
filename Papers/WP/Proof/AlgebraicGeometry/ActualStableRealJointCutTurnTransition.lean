import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnMetric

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

variable {B : RealModel d →L[ℝ] RealModel d}
    {f : RealModel d → RealModel d}

theorem transition_generator (hf : DifferentiableAt ℝ f x)
    (ht : ∀ s, f (linearTurn A s x) = linearTurn B s (f x)) :
    fderiv ℝ f x (A x) = B (f x) := by
  have hh : HasFDerivAt f (fderiv ℝ f x) (linearTurn A 0 x) := by
    simpa only [turn_read,zero_smul,add_zero] using hf.hasFDerivAt
  have hv := hh.comp_hasDerivAt 0 (turn_deriv A x)
  simp only [Function.comp_def, ht] at hv
  exact hv.unique (turn_deriv B (f x))

theorem transition_derivative {s : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ f (linearTurn A s x))
    (ht : ∀ᶠ y in 𝓝 x, f (linearTurn A s y) = linearTurn B s (f y)) (v : V) :
    fderiv ℝ f (linearTurn A s x) (linearTurn A s v) =
      linearTurn B s (fderiv ℝ f x v) := by
  have hl := hg.hasFDerivAt.comp x (linearTurn A s).hasFDerivAt
  have hr := (linearTurn B s).hasFDerivAt.comp x hf.hasFDerivAt
  have he : f ∘ linearTurn A s =ᶠ[𝓝 x] linearTurn B s ∘ f := ht
  exact DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he)) v

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
