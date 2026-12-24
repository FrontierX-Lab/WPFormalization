import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-! Finite Cartier cuts retain their full scheme multiplicities when the
original regular equation is replaced by a power. -/

noncomputable section
set_option autoImplicit false

open scoped Pointwise

namespace WP.AlgebraicGeometry

universe u v

variable {K : Type u} {A : Type v} [Field K] [CommRing A] [Algebra K A]

private theorem finrank_mulQuot (b : A) (I : Ideal A) (hb : b ∈ nonZeroDivisors A)
    [Module.Finite K (A ⧸ I)] [Module.Finite K (A ⧸ Ideal.span {b})] :
    Module.Finite K (A ⧸ b • I) ∧
      Module.finrank K (A ⧸ b • I) =
        Module.finrank K (A ⧸ I) + Module.finrank K (A ⧸ Ideal.span {b}) := by
  let f := (Ideal.mulQuot b I).restrictScalars K
  let g := (Ideal.quotOfMul b I).restrictScalars K
  have hf : Function.Injective f := Ideal.mulQuot_injective I hb
  have hg : Function.Surjective g := Ideal.quotOfMul_surjective I
  have he : Function.Exact f g := Ideal.exact_mulQuot_quotOfMul I
  let hFinite := Module.Finite.of_exact he hg
  let : Module.Finite K (A ⧸ b • I) := hFinite
  have hRange : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg
  have hKer : LinearMap.ker g = LinearMap.range f := LinearMap.exact_iff.mp he
  have hRank := LinearMap.finrank_range_add_finrank_ker g
  rw [hRange, finrank_top, hKer, ← (LinearEquiv.ofInjective f hf).finrank_eq, add_comm] at hRank
  exact ⟨hFinite, hRank.symm⟩

/-- The actual quotient by a power of a regular equation is finite and its
degree over the original field is the power times the original degree. -/
theorem actualAffineCartierPowerQuotient_finrank (t : A) (ht : t ∈ nonZeroDivisors A)
    [Module.Finite K (A ⧸ Ideal.span {t})] (n : ℕ) :
    Module.Finite K (A ⧸ Ideal.span {t ^ n}) ∧
      Module.finrank K (A ⧸ Ideal.span {t ^ n}) =
        n * Module.finrank K (A ⧸ Ideal.span {t}) := by
  induction n with
  | zero =>
      rw [pow_zero, Ideal.span_singleton_one, zero_mul]
      let : Subsingleton (A ⧸ (⊤ : Ideal A)) := Ideal.Quotient.subsingleton_iff.mpr rfl
      exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  | succ n ih =>
      let : Module.Finite K (A ⧸ Ideal.span {t ^ n}) := ih.1
      have hSpan : t • Ideal.span {t ^ n} = Ideal.span {t * t ^ n} := by
        rw [← Submodule.singleton_set_smul (Ideal.span {t ^ n}) t]
        simp [← Ideal.submodule_span_eq, Submodule.set_smul_span]
      have h := finrank_mulQuot (K := K) t (Ideal.span {t ^ n}) ht
      rw [hSpan, ih.2, ← pow_succ' t n] at h
      simpa only [Nat.succ_mul] using h

end WP.AlgebraicGeometry
