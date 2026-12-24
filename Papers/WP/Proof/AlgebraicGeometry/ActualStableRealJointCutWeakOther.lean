import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakInner

/-! Other short cuffs generate normal covectors that annihilate the frozen flux. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


private theorem wedge_shift_pair (q : E →L[ℝ] ℝ) (θ : Alt d 1) (u v : E) :
    realModelOneWedge q θ ![u, v] = q u * θ ![v] - q v * θ ![u] := by
  rw [realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀, h₁, sub_eq_add_neg]


def otherNormals (Q B T : Alt d 2) (θ : Alt d 1) (ζ : E →L[ℝ] ℝ) : Set (E →L[ℝ] ℝ) :=
  {ν | ∃ τ, τ ≠ 0 ∧ ν τ = 0 ∧ ζ τ = 0 ∧ θ ![τ] = 0 ∧
    ∀ v, ν v = 0 → Q ![τ, v] = 0 ∧ B ![τ, v] = 0 ∧ T ![τ, v] = 0}

theorem level_annihilate (Q B T : Alt d 2) (θ : Alt d 1) (ζ ξ : E →L[ℝ] ℝ)
    (m t : ℝ) (h : ξ ∈ Submodule.span ℝ (otherNormals Q B T θ ζ)) :
    boundaryFlux (levelForm Q T θ ζ m t) B θ ξ = 0 := by
  induction h using Submodule.span_induction with
  | mem ν hn =>
    obtain ⟨τ, hτ, hν, hζ, hθ, hv⟩ := hn
    refine flux_cancel _ _ _ _ τ hτ hν hθ ?_ ?_
    · intro v hh
      obtain ⟨h₁, _, h₂⟩ := hv v hh
      rw [levelForm, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply,
        h₁, ContinuousAlternatingMap.smul_apply, h₂, wedge_shift_pair]
      simp [hζ, hθ]
    · intro v hh
      rw [add_sub_cancel, (hv v hh).2.1]
  | zero => exact flux_zero _ _ _
  | add ν κ _ _ hν hκ => rw [boundary_add, hν, hκ, add_zero]
  | smul a ν _ hν =>
    unfold boundaryFlux at *
    rw [flux_smul, hν, mul_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
