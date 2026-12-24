import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistMixed

/-! Uniform first and second derivative bounds on a shrinking moment band. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory
open scoped _root_.Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "V₀" => cover hr
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "V" => RealModel d₀
local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

open Physical OpenSmoothChartArrows WP.External Weak Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)


local notation "W₂" => heightWeight (hr := hr)

theorem waist_rise_cost :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (s m : ℝ), 0 < s → m ∈ Set.Ioo (s / 2) (3 * s) →
      ‖deriv (rise s) m‖ * m ≤ A ∧ ‖deriv (deriv (rise s)) m‖ * m ^ 2 ≤ A := by
  have hf := (rise_smooth 1)
  have hg := (rise_first_smooth 1)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 3)).exists_bound_of_continuousOn
    (hg.continuous_deriv le_rfl).continuousOn
  refine ⟨max (|B| * 3) (|C| * 3 ^ 2),le_max_of_le_left (by positivity),?_⟩
  intro s m hs hm
  have he : rise s = (rise 1) ∘ fun x => x / s := by ext x; simp [rise]
  have hu : m / s ∈ Set.Icc (0 : ℝ) 3 :=
    ⟨div_nonneg ((half_pos hs).trans hm.1).le hs.le,(div_le_iff₀ hs).mpr hm.2.le⟩
  have hd (x : ℝ) : deriv (rise s) x = deriv (rise 1) (x / s) * (1 / s) := by
    rw [he]
    exact (((hf.differentiable one_ne_zero) (x / s)).hasDerivAt.comp x
      ((hasDerivAt_id' x).div_const s)).deriv
  have hv : deriv (deriv (rise s)) m = deriv (deriv (rise 1)) (m / s) * (1 / s) * (1 / s) := by
    rw [funext hd]
    exact ((((hg.differentiable one_ne_zero) (m / s)).hasDerivAt.comp m
      ((hasDerivAt_id' m).div_const s)).mul_const (1 / s)).deriv
  have h₀ : ‖1 / s‖ = 1 / s := Real.norm_of_nonneg (by positivity)
  constructor
  · rw [hd,norm_mul,h₀,mul_assoc,one_div,inv_mul_eq_div]
    exact le_max_of_le_left (mul_le_mul ((hB _ hu).trans (le_abs_self _)) hu.2 hu.1
      (abs_nonneg _))
  rw [hv,norm_mul,norm_mul,h₀]
  have h := mul_le_mul ((hC _ hu).trans (le_abs_self _))
    (pow_le_pow_left₀ hu.1 hu.2 2) (sq_nonneg _) (abs_nonneg _)
  apply le_max_of_le_right
  exact le_trans (le_of_eq (by ring)) h

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
