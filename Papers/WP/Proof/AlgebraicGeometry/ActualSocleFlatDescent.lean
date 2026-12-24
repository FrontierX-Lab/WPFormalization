import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSocleDerivation
import Papers.WP.Proof.AlgebraicGeometry.ActualNilpotentQuotientBasis
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Flat.Stability
import Mathlib.Algebra.Module.FinitePresentation

/-! Descent of a linear functional on relations along flat charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

variable {R S M : Type} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing S] [AddCommGroup M] [Module R M] [Module.Finite R M]

theorem descend (x : M)
    (h : ∀ (m : Ideal S), m.IsMaximal →
      ∃ (T : Type) (_ : CommRing T) (_ : Algebra S T) (_ : Flat S T)
        (_ : Algebra R T) (_ : IsScalarTower R S T)
        (q : Ideal T) (_ : q ≠ ⊤) (_ : m ≤ q.comap (algebraMap S T))
        (f : M →ₗ[R] T), f x = 1) :
    ∃ f : M →ₗ[R] S, f x = 1 := by
  classical
  let y : S ⊗[R] M := 1 ⊗ₜ[R] x
  let d : ((S ⊗[R] M) →ₗ[S] S) →ₗ[S] S := LinearMap.applyₗ y
  suffices h : LinearMap.range d = ⊤ by
    obtain ⟨f, hf⟩ := LinearMap.range_eq_top.mp h 1
    exact ⟨TensorProduct.AlgebraTensorModule.curry f 1, hf⟩
  by_contra hne
  obtain ⟨m, hm, hdm⟩ := Ideal.exists_le_maximal _ hne
  obtain ⟨T, _, _, _, _, _, q, hq, hmq, f, hf⟩ := h m hm
  let _ : Module.FinitePresentation S (S ⊗[R] M) := Module.finitePresentation_of_finite _ _
  obtain ⟨k, a, b, e⟩ :=
    Module.Flat.exists_factorization_of_finitePresentation (LinearMap.liftBaseChange S f)
  have hy : b (a y) = 1 := by
    change (b.comp a) _ = _
    rw [← e, LinearMap.liftBaseChange_tmul, one_smul, hf]
  apply hq
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← hy, ← Finsupp.sum_single (a y), Finsupp.sum, map_sum]
  apply q.sum_mem
  intro i _
  have hi : a y i ∈ m := hdm (show a y i ∈ LinearMap.range d from
    ⟨(Finsupp.lapply i).comp a, rfl⟩)
  rw [← Finsupp.smul_single_one, map_smul, Algebra.smul_def, mul_comm]
  exact q.mul_mem_left _ (hmq hi)

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
