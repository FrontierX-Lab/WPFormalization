import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Finite boundary constraints and a compact normalized cutoff give a finite
spectral subspace. No closedness of its image is required. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set

namespace WP.V5.Spectral.OperatorFormCore

variable {V B J : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup B] [Module ℂ B]
  [FiniteDimensional ℂ B] [NormedAddCommGroup J] [NormedSpace ℂ J]

/-- A cutoff that is injective after finitely many linear constraints has a
finite-dimensional source when the normalized cutoff image is precompact. -/
theorem finiteDimensional_of_compact_cutoff_on_finite_constraint_kernel
    (T : V →ₗ[ℂ] B) (P : T.ker →ₗ[ℂ] J)
    (hInjective : ∀ x : T.ker, P x = 0 → x = 0)
    (hCompact : TotallyBounded {y : J | ∃ x : T.ker, P x = y ∧ ‖y‖ ≤ 1}) :
    FiniteDimensional ℂ V := by
  let U := P.range
  have hU : TotallyBounded (closedBall (0 : U) 1) := by
    apply (totallyBounded_image_iff ((isometry_subtype_coe (s := (U : Set J))).isUniformInducing)).mp
    apply hCompact.subset
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨x, hx⟩ := u.property
    rw [mem_closedBall, dist_zero_right] at hu
    exact ⟨x, hx, hu⟩
  let : FiniteDimensional ℂ U :=
    FiniteDimensional.of_totallyBounded_nhds_zero ℂ (closedBall_mem_nhds 0 zero_lt_one) hU
  have hR : Injective P := by
    apply P.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    exact hInjective x (LinearMap.mem_ker.mp hx)
  let : FiniteDimensional ℂ T.ker :=
    FiniteDimensional.of_injective P.rangeRestrict
      (fun _ _ h => hR (congrArg Subtype.val h))
  let M := (⊤ : Submodule ℂ B).comap T
  let : FiniteDimensional ℂ M := inferInstanceAs (FiniteDimensional ℂ ((⊤ : Submodule ℂ B).comap T))
  exact FiniteDimensional.of_surjective M.subtype (fun v => ⟨⟨v, by simp [M]⟩, rfl⟩)

end WP.V5.Spectral.OperatorFormCore
