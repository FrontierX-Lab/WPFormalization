import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The finite-dimensional branch count obtained from a quotient of the
component constants by their common diagonal. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

/-- If the component constants surject onto the defect and the common
constant lies in the kernel, every independent branch class uses one of
at most the number of components minus one dimensions. -/
theorem actualTrinionBranchRankBudget {K C E M : Type*} [Field K]
    [Finite C] [Nonempty C] [Finite E] [AddCommGroup M] [Module K M]
    (g : (C → K) →ₗ[K] M) (hg : Function.Surjective g) (hdiag : g (fun _ => 1) = 0)
    (j : (E → K) →ₗ[K] M) (hj : Function.Injective j) :
    Nat.card E + 1 ≤ Nat.card C := by
  classical
  let := Fintype.ofFinite C
  let := Fintype.ofFinite E
  let : Module.Finite K M := Module.Finite.of_surjective g hg
  let d : K →ₗ[K] (C → K) := LinearMap.toSpanSingleton K _ (fun _ => 1)
  let l : K →ₗ[K] g.ker :=
    d.codRestrict g.ker (fun k => by
      change g (d k) = 0
      simp [d, LinearMap.toSpanSingleton_apply, hdiag])
  have hl : Function.Injective l := by
    intro a b hab
    let c : C := Classical.choice inferInstance
    have he := congrArg (fun v : g.ker => v.val c) hab
    simpa [l, d, LinearMap.toSpanSingleton_apply, smul_eq_mul] using he
  have hkernel : 1 ≤ Module.finrank K g.ker := by
    simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hl
  have hlower : Nat.card E ≤ Module.finrank K M := by
    simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using
      LinearMap.finrank_le_finrank_of_injective hj
  have hrank := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.mpr hg, finrank_top,
    Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hrank
  omega

end WP.AlgebraicGeometry
