import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnMean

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


def flat (b : V → Cov) (x : V) : Alt d 1 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (b x)

theorem flat_apply (b : V → Cov) (x v : V) : flat b x ![v] = b x v := rfl

theorem flat_deriv (hb : DifferentiableAt ℝ b x) (hd : DifferentiableAt ℝ (flat b) x)
    (u v : V) :
    extDeriv (flat b) x ![u,v] = fderiv ℝ b x u v - fderiv ℝ b x v u := by
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  have hf (w : V) : fderiv ℝ (fun y => flat b y ![w]) x =
      (fderiv ℝ b x).flip w := by
    simp only [flat_apply]
    simpa using (hb.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
  rw [extDeriv_apply hd, Fin.sum_univ_two, h₀, h₁, hf, hf]
  simp [sub_eq_add_neg]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
