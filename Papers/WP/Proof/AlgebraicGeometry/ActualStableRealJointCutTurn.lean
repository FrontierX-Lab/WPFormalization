import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOneCircle

/-! A pulled-back angular differential needs only first derivatives of the chart. -/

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


variable {a : ℝ} {x : RealModel d} {μ δ : RealModel d → ℝ} {θ : RealModel d → Alt d 1}
  {H : RealModel d → Alt d 2} {Ω : Alt d 2}


def turn (a : ℝ) (μ δ : V → ℝ) (θ : V → Alt d 1) (H : V → Alt d 2) (x : V) :=
  correction a (δ x) (μ x) • H x +
    realModelOneWedge ((factor a (δ x) (μ x) - 1) • fderiv ℝ μ x +
      widthSlope ((a - μ x) / δ x) • fderiv ℝ δ x) (θ x)

def Turns (a : ℝ) (μ : V → ℝ) (θ : V → Alt d 1) (H : V → Alt d 2)
    (Ω : Alt d 2) (x : V) : Prop :=
  μ x < a → ∃ τ : V, θ x ![τ] = 1 ∧ (∀ v, H x ![τ, v] = 0) ∧
    ∀ v, Ω ![τ, v] = -fderiv ℝ μ x v

def BandActive (a : ℝ) (μ : V → ℝ) (θ : V → Alt d 1) (H : V → Alt d 2)
    (x : V) : Prop :=
  (∀ᶠ y in 𝓝 x, a ≤ μ y) ∨
    ContDiffAt ℝ 1 μ x ∧ ContinuousAt θ x ∧ ContinuousAt H x

theorem turn_extDeriv (a : ℝ) (hm : DifferentiableAt ℝ μ x) (ht : DifferentiableAt ℝ θ x)
    (hs : DifferentiableAt ℝ δ x) (hp : 0 < δ x) :
    turn a μ δ θ (extDeriv θ) x = extDeriv (circle a μ δ θ) x := by
  have h := taper_rule a hm hs hp
  unfold circle
  rw [realModel_extDeriv_fun_smul (fun y => correction a (δ y) (μ y)) θ x h.differentiableAt ht,
    h.fderiv, add_comm (realModelOneWedge _ _)]
  rfl

theorem one_zero (w : Alt d 1) : realModelOneWedge (0 : V →L[ℝ] ℝ) w = 0 := by
  have hh := one_bound (0 : V →L[ℝ] ℝ) w
  rw [norm_zero, mul_zero, zero_mul] at hh
  exact norm_le_zero_iff.mp hh

theorem turn_zero (θ : V → Alt d 1) (H : V → Alt d 2)
    (hp : 0 < δ x) (ha : a ≤ μ x) : turn a μ δ θ H x = 0 := by
  rw [turn, (correction_zero hp ha).1, (correction_zero hp ha).2,
    slope_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hp.le), sub_self,
    zero_smul, zero_smul, zero_smul, zero_add, zero_add, one_zero]

theorem Turns.density (h : Turns a μ θ H Ω x) (ha : μ x < a) (δ : V → ℝ) :
    let Z := Ω + correction a (δ x) (μ x) • H x
    liouville (Ω + turn a μ δ θ H x) =
      factor a (δ x) (μ x) * liouville Z +
        (liouville (Z + edge a μ δ θ x) - liouville Z) := by
  intro Z
  obtain ⟨τ, ht, hd, hw⟩ := h ha
  have hz : ∀ v, Z ![τ, v] = -fderiv ℝ μ x v := by
    intro v
    unfold Z
    rw [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      hw, hd, smul_zero, add_zero]
  rw [turn, ← add_assoc, one_density, twist_density τ _ _ _ ht hz,
    show 1 + (factor a (δ x) (μ x) - 1) = factor a (δ x) (μ x) by ring]
  rfl

theorem Turns.inner (h : Turns a μ θ H Ω x) (hp : 0 < δ x) (ha : μ x + δ x < a) :
    liouville (Ω + turn a μ δ θ H x) = 0 := by
  rw [h.density (by linarith) δ, (correction_exact hp ha).2, edge,
    slope_right ((one_lt_div hp).mpr (by linarith)), zero_smul, one_zero,
    zero_mul, add_zero, sub_self, zero_add]

end Surgery

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
