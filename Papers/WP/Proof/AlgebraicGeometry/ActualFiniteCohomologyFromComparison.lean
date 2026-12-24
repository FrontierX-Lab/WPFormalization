import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Noetherian.Basic

/-! A finite defect on degree-zero coefficients and an injective cycle
comparison transfer finite cohomology back to the original complex. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K C₀ C₁ D₀ D₁ : Type} [Field K]
  [AddCommGroup C₀] [AddCommGroup C₁] [AddCommGroup D₀] [AddCommGroup D₁]
  [Module K C₀] [Module K C₁] [Module K D₀] [Module K D₁]

/-- For actual boundary maps into cycles, an injective cycle comparison
with finite coefficient defect transfers finiteness of the target
cohomology to the original cohomology. -/
theorem actualFiniteCohomology_of_injective_cycleComparison
    (d : C₀ →ₗ[K] C₁) (e : D₀ →ₗ[K] D₁) (a : C₀ →ₗ[K] D₀) (b : C₁ →ₗ[K] D₁)
    (h : b.comp d = e.comp a) (hb : Function.Injective b)
    [Module.Finite K (D₀ ⧸ a.range)] [Module.Finite K (D₁ ⧸ e.range)] :
    Module.Finite K (C₁ ⧸ d.range) := by
  let U := (e.comp a).range
  let V := e.range
  have hUV : U ≤ V := LinearMap.range_comp_le_range _ _
  let q := U.mkQ.comp e
  have ha : a.range ≤ q.ker := by
    rintro _ ⟨x, rfl⟩
    change U.mkQ (e (a x)) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
  let L := a.range.liftQ q ha
  have hL : LinearMap.range L = V.map U.mkQ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := a.range.mkQ_surjective y
      exact ⟨e z, ⟨z, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨a.range.mkQ z, rfl⟩
  have : Module.Finite K L.range :=
    Module.Finite.of_surjective L.rangeRestrict L.surjective_rangeRestrict
  let : Module.Finite K (V.map U.mkQ) := hL ▸ ‹Module.Finite K L.range›
  let : Module.Finite K ((D₁ ⧸ U) ⧸ V.map U.mkQ) :=
    Module.Finite.equiv (Submodule.quotientQuotientEquivQuotient U V hUV).symm
  let : Module.Finite K (D₁ ⧸ U) := Module.Finite.of_submodule_quotient (V.map U.mkQ)
  have hRU : d.range ≤ U.comap b := by
    rintro _ ⟨x, rfl⟩
    change b (d x) ∈ U
    exact ⟨x, LinearMap.congr_fun h x |>.symm⟩
  let B := d.range.mapQ U b hRU
  have hi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := d.range.mkQ_surjective x
    change U.mkQ (b y) = 0 at hx
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hx
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, hb ?_⟩
    exact (LinearMap.congr_fun h z).trans hz
  exact Module.Finite.of_injective B hi

end WP.AlgebraicGeometry.MarkedCurves
