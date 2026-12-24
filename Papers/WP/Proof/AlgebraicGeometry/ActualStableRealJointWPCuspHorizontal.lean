import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspMajorant

/-! Obtain operator bounds and smoothness from finitely many base directions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : ℂ → ℝ} {x : ℂ} {r : ℝ}

local notation "D" r:max => closedBall (0 : ℂ) r
local notation "S" r:max => sphere (0 : ℂ) r

variable {a : E} {s : ℝ} {u v : E × ℂ → ℝ}
local notation "K" => ball a s

open MeasureTheory
open scoped Real

variable {m l : ℂ → ℝ} {n : ℕ}
local notation "U" => ball a r

def horizontal (u : E × ℂ → ℝ) (p : E × ℂ) :=
  (fderiv ℝ u p).comp (ContinuousLinearMap.inl ℝ E ℂ)

theorem horizontal_base (u : E × ℂ → ℝ) (p : E × ℂ) (b : E) :
    horizontal u p b = baseDir b u p := rfl

variable [FiniteDimensional ℝ E]
local notation "I" => Fin (Module.finrank ℝ E)
local notation "e" => Module.finBasis ℝ E
local notation "c" i:max => LinearMap.toContinuousLinearMap (Module.Basis.coord (e) i)

theorem horizontal_sum (L : E →L[ℝ] ℝ) : L = ∑ i : I, L ((e) i) • (c i) := by
  ext t
  have h := congrArg L ((e).sum_repr t)
  have hco (i : I) : (c i) t = (e).repr t i := rfl
  rw [_root_.sum_apply]
  simpa only [map_sum, map_smul, smul_eq_mul, _root_.smul_apply,
    hco, mul_comm] using h.symm

theorem horizontal_norm (h : Envelope a r m 1 u) :
    ∃ B : ℝ, ∀ y ∈ U, ∀ z ∈ D r, z ≠ 0 → ‖horizontal u (y, z)‖ ≤ B * ‖m z‖ := by
  choose A _ hA using fun i : I => (h.base ((e) i)).estimate
  refine ⟨∑ i : I, A i * ‖c i‖, ?_⟩
  intro y hy z hz hn
  rw [horizontal_sum (horizontal u (y, z)), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, mul_right_comm (A i), horizontal_base]
  exact mul_le_mul_of_nonneg_right (hA i _ hy _ hz hn) (norm_nonneg _)

theorem horizontal_smooth {F : E → E →L[ℝ] ℝ} {n : ℕ∞ω}
    (h : ∀ b, ContDiffOn ℝ n (fun y => F y b) (ball a r)) : ContDiffOn ℝ n F (ball a r) := by
  have he : F = fun y => ∑ i : I, F y ((e) i) • (c i) := funext fun _ => horizontal_sum _
  rw [he]
  exact ContDiffOn.sum fun i _ => (h ((e) i)).smul contDiffOn_const

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
