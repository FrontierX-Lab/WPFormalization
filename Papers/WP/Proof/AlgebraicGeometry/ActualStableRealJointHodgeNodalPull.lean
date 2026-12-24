import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeDegree
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeReparam

/-! Restrictions of the trace along the parameter spaces of the ordered node branches. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open ComplexEtale

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
variable {u : U} {φ : U → V}

variable {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Patch (φ u)}
    (f₁ : Arrow x₀ x₁) (f₂ : Arrow x₁ x₂) (f₃ : Arrow x₂ x₃)
    (f₄ : Arrow x₃ x₄) (f₅ : Arrow x₄ x₅) (f₆ : Arrow x₅ x₆)
    (f₇ : Arrow x₆ x₇) (f₈ : Arrow x₇ x₈) (f₉ : Arrow x₈ x₉)


theorem ninth_pull (h : AnalyticAt ℂ φ u) :
    exteriorPower.map 9 (pre (fderiv ℂ φ u)) (ninth f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉) =
      ninth (f₁.pull h) (f₂.pull h) (f₃.pull h) (f₄.pull h) (f₅.pull h)
        (f₆.pull h) (f₇.pull h) (f₈.pull h) (f₉.pull h) := by
  apply Subtype.ext
  rw [exteriorPower.coe_map]
  exact traceNine_pull f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ h

theorem restrict_zero [FiniteDimensional ℂ U] (h : AnalyticAt ℂ φ u)
    (hd : Module.finrank ℂ U < 9) :
    restrict (fderiv ℂ φ u) (traceNine f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉) = 0 := by
  rw [traceNine_pull f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ h]
  exact below_nine _ _ _ _ _ _ _ _ _ hd

omit [CompleteSpace V]

private theorem map_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hd : Module.finrank ℂ E < 9)
    (p : E →L[ℂ] V) (T : ⋀[ℂ]^9 (V →L[ℂ] ℂ)) :
    restrict p T.val = 0 := by
  have ht : Module.finrank ℂ (⋀[ℂ]^9 (E →L[ℂ] ℂ)) = 0 :=
    (degree_rank (V := E)).trans (Nat.choose_eq_zero_of_lt hd)
  have ht' := Module.finrank_zero_iff.mp ht
  have h := ht'.elim (exteriorPower.map 9 (pre p) T) 0
  rw [show restrict p T.val = _ from (exteriorPower.coe_map (pre p) T).symm, h]
  rfl

/-- Restriction of a holomorphic nine-form to the model of the ordered nonseparating branch. -/
theorem loop_zero (p : Model (WP.dimension 3 2) →L[ℂ] V)
    (T : ⋀[ℂ]^9 (V →L[ℂ] ℂ)) : restrict p T.val = 0 := by
  refine map_zero ?_ p T
  unfold Model
  rw [Module.finrank_pi,Fintype.card_fin]
  decide

/-- The three possible separating types of the same unmarked genus-four curve. -/
theorem separating_zero (j : Fin 3)
    (p : (Model (WP.dimension (j.val + 1) 1) × Model (WP.dimension (3 - j.val) 1)) →L[ℂ] V)
    (T : ⋀[ℂ]^9 (V →L[ℂ] ℂ)) : restrict p T.val = 0 := by
  refine map_zero ?_ p T
  unfold Model
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]
  fin_cases j <;> decide

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
