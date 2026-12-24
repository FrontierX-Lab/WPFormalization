import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTwistDensity

/-! The exact density of a cut and the collapse of its top power on the inner region. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical

open ComplexEtale

variable {d : ℕ}
local notation "V" => RealModel d

variable {x : RealModel d} {μ : RealModel d → ℝ} {θ : RealModel d → Alt d 1}
  {τ : RealModel d} {Ω : Alt d 2}

theorem cut_density (hm : DifferentiableAt ℝ μ x) (hθ : DifferentiableAt ℝ θ x)
    (ht : θ x ![τ] = 1) (hd : ∀ v, extDeriv θ x ![τ, v] = 0)
    (hw : ∀ v, Ω ![τ, v] = -fderiv ℝ μ x v)
    {φ : ℝ → ℝ} {u : ℝ} (hφ : HasDerivAt φ u (μ x)) :
    liouville (Ω + extDeriv (fun y => φ (μ y) • θ y) x) =
      (1 + u) * liouville (Ω + φ (μ x) • extDeriv θ x) := by
  have hp := hφ.hasFDerivAt.comp x hm.hasFDerivAt
  have hq : fderiv ℝ (fun y => φ (μ y)) x = u • fderiv ℝ μ x := by
    rw [show (fun y => φ (μ y)) = φ ∘ μ from rfl, hp.fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    simp [mul_comm]
  rw [realModel_extDeriv_fun_smul (fun y => φ (μ y)) θ x hp.differentiableAt hθ, hq,
    add_comm (realModelOneWedge _ _), ← add_assoc]
  refine twist_density τ _ _ _ ht ?_ u
  intro v
  rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    hw, hd, smul_zero, add_zero]

theorem cut_inner (hm : DifferentiableAt ℝ μ x) (hθ : DifferentiableAt ℝ θ x)
    (ht : θ x ![τ] = 1) (hd : ∀ v, extDeriv θ x ![τ, v] = 0)
    (hw : ∀ v, Ω ![τ, v] = -fderiv ℝ μ x v) (a : ℝ) :
    liouville (Ω + extDeriv (fun y => (a - μ y) • θ y) x) = 0 := by
  have hφ : HasDerivAt (fun t => a - t) (-1) (μ x) := (hasDerivAt_id' _).const_sub _
  rw [cut_density hm hθ ht hd hw hφ, add_neg_cancel, zero_mul]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
