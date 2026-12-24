import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeExterior

/-! Exterior degree nine on the ambient and nonseparating normalization charts. -/

noncomputable section
set_option autoImplicit false

open Matrix Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : V}

theorem degree_rank [FiniteDimensional ℂ V] :
    Module.finrank ℂ (⋀[ℂ]^9 (V →L[ℂ] ℂ)) = (Module.finrank ℂ V).choose 9 := by
  let e : (V →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (V →L[ℂ] ℂ) := LinearMap.toContinuousLinearMap
  rw [exteriorPower.finrank_eq, ← e.finrank_eq, Module.finrank_linearMap ℂ ℂ,
    Module.finrank_self, mul_one]

variable {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ : Patch u}
    (f₁ : Arrow x₀ x₁) (f₂ : Arrow x₁ x₂) (f₃ : Arrow x₂ x₃)
    (f₄ : Arrow x₃ x₄) (f₅ : Arrow x₄ x₅) (f₆ : Arrow x₅ x₆)
    (f₇ : Arrow x₆ x₇) (f₈ : Arrow x₇ x₈) (f₉ : Arrow x₈ x₉)


private theorem value_zero (h : Subsingleton (⋀[ℂ]^9 (V →L[ℂ] ℂ)))
    (x : ⋀[ℂ]^9 (V →L[ℂ] ℂ)) : x.val = 0 :=
  congrArg (fun y : ⋀[ℂ]^9 (V →L[ℂ] ℂ) => y.val) (h.elim x 0)

theorem below_nine [FiniteDimensional ℂ V] (hd : Module.finrank ℂ V < 9) :
    traceNine f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ = 0 := by
  have ht : Module.finrank ℂ (⋀[ℂ]^9 (V →L[ℂ] ℂ)) = 0 :=
    (degree_rank (V := V)).trans (Nat.choose_eq_zero_of_lt hd)
  have hi := Module.finrank_zero_iff.mp ht
  exact value_zero hi (ninth f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉)

open ComplexEtale

theorem ambient_rank :
    Module.finrank ℂ (⋀[ℂ]^9 (Model (WP.dimension 4 0) →L[ℂ] ℂ)) = 1 := by
  rw [degree_rank]
  unfold Model
  rw [Module.finrank_pi, Fintype.card_fin]
  decide

theorem node_rank :
    Module.finrank ℂ (⋀[ℂ]^9 (Model (WP.dimension 3 2) →L[ℂ] ℂ)) = 0 := by
  rw [degree_rank]
  unfold Model
  rw [Module.finrank_pi, Fintype.card_fin]
  decide

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
