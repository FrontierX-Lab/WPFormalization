import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWidthSlope
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOneDensity

/-! The exact change of the angular density under a variable transition width. -/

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

namespace Surgery


def edge (a : ℝ) (μ δ : V → ℝ) (θ : V → Alt d 1) (x : V) :=
  realModelOneWedge (widthSlope ((a - μ x) / δ x) • fderiv ℝ δ x) (θ x)

def circle (a : ℝ) (μ δ : V → ℝ) (θ : V → Alt d 1) (x : V) :=
  correction a (δ x) (μ x) • θ x

variable {x : RealModel d} {μ δ : RealModel d → ℝ} {θ : RealModel d → Alt d 1}
  {τ : RealModel d} {Ω : Alt d 2}

theorem circle_density (hm : DifferentiableAt ℝ μ x) (hθ : DifferentiableAt ℝ θ x)
    (ht : θ x ![τ] = 1) (hd : ∀ v, extDeriv θ x ![τ, v] = 0)
    (hw : ∀ v, Ω ![τ, v] = -fderiv ℝ μ x v)
    (a : ℝ) (hs : DifferentiableAt ℝ δ x) (hp : 0 < δ x) :
    let Z := Ω + correction a (δ x) (μ x) • extDeriv θ x
    liouville (Ω + extDeriv (circle a μ δ θ) x) =
      factor a (δ x) (μ x) * liouville Z +
        (liouville (Z + edge a μ δ θ x) - liouville Z) := by
  intro Z
  have h := taper_rule a hm hs hp
  unfold circle
  rw [realModel_extDeriv_fun_smul (fun y => correction a (δ y) (μ y)) θ x h.differentiableAt hθ,
    h.fderiv, add_comm (realModelOneWedge _ _), ← add_assoc, one_density]
  have hz : ∀ v, Z ![τ, v] = -fderiv ℝ μ x v := by
    intro v
    unfold Z
    rw [ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, hw, hd, smul_zero, add_zero]
  rw [twist_density τ _ _ _ ht hz, show 1 + (factor a (δ x) (μ x) - 1) = factor a (δ x) (μ x) by
    ring]
  rfl

theorem one_bound (q : V →L[ℝ] ℝ) (w : Alt d 1) :
    ‖realModelOneWedge q w‖ ≤ 2 * ‖q‖ * ‖w‖ := by
  unfold realModelOneWedge
  refine (ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  norm_num
  ring_nf
  exact le_rfl

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
