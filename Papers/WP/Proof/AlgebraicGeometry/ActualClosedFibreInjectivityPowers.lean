import Papers.WP.Proof.AlgebraicGeometry.ActualQuotientCyclicCoefficientSequence
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! Detection of degree-zero cocycles on infinitesimal neighbourhoods of a closed fibre. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module R N] (d : M →ₗ[R] N)

private theorem tensorSquare {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (u : A →ₗ[R] B) (x : A ⊗[R] M) :
    d.lTensor B (u.rTensor M x) = u.rTensor N (d.lTensor A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem injectiveTensorExtension [Module.Flat R N]
    {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
    [Module R A] [Module R B] [Module R D] (i : A →ₗ[R] B) (p : B →ₗ[R] D)
    (hi : Function.Injective i) (hp : Function.Surjective p) (he : Function.Exact i p)
    (hA : Function.Injective (d.lTensor A)) (hD : Function.Injective (d.lTensor D)) :
    Function.Injective (d.lTensor B) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  have hq : p.rTensor M z = 0 := hD (by rw [tensorSquare, hz, map_zero, map_zero])
  obtain ⟨x, hx⟩ := (rTensor_exact M he hp z).mp hq
  have hiN := Module.Flat.rTensor_preserves_injective_linearMap (M := N) i hi
  have hx0 : d.lTensor A x = 0 := hiN (by rw [← tensorSquare, hx, hz, map_zero])
  rw [← hx, hA (hx0.trans (map_zero _).symm), map_zero]

variable [IsNoetherianRing R] [Module.Flat R N] (m : Ideal R) [m.IsMaximal]

/-- Injectivity on the closed fibre persists for every cyclic quotient annihilated by
a power of its maximal ideal. Only the target of the differential needs to be flat. -/
theorem actualClosedFibreInjective_onCyclicThickening
    (h : Function.Injective (d.lTensor (R ⧸ m))) (n : ℕ) (I : Ideal R) (hI : m ^ n ≤ I) :
    Function.Injective (d.lTensor (R ⧸ I)) := by
  classical
  let hw : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  revert hI
  induction I using hw.induction with
  | ind I ih =>
    intro hI
    by_cases ht : I = ⊤
    · let : Subsingleton (R ⧸ I) := ⟨fun x y => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hzero (c : R) : Ideal.Quotient.mk I c = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [ht]
          trivial
        rw [hzero a, hzero b]⟩
      exact fun {_ _} _ => Subsingleton.elim _ _
    by_contra hbad
    have prime : I.IsPrime := by
      refine ⟨ht, ?_⟩
      intro a b hab
      by_cases ha : a ∈ I
      · exact Or.inl ha
      by_cases hb : b ∈ I
      · exact Or.inr hb
      exfalso
      obtain ⟨J, K, i, p, hJ, hK, hbJ, haK, hi, hp, he, _⟩ :=
        actualQuotientCyclicCoefficientSequence I a
      have hj : I < J := lt_of_le_of_ne hJ (fun e => hb (e.symm ▸ hbJ b hab))
      have hk : I < K := lt_of_le_of_ne hK (fun e => ha (e.symm ▸ haK))
      exact hbad (injectiveTensorExtension d i p hi hp he
        (ih J hj (hI.trans hJ)) (ih K hk (hI.trans hK)))
    have hm : m ≤ I := fun _ ha => prime.mem_of_pow_mem n (hI (Ideal.pow_mem_pow ha n))
    apply hbad
    rw [← (inferInstance : m.IsMaximal).eq_of_le ht hm]
    exact h

/-- A cochain vanishing under the differential modulo a thickening already vanishes
in that same quotient. This applies to every power and to its sum with any prime ideal. -/
theorem actualClosedFibreInjective_mem_smul_of_map_mem
    (h : Function.Injective (d.lTensor (R ⧸ m))) (n : ℕ) (I : Ideal R) (hI : m ^ n ≤ I)
    (x : M) (hx : d x ∈ I • (⊤ : Submodule R N)) : x ∈ I • (⊤ : Submodule R M) := by
  rw [← LinearMap.ker_tensorProductMk N (I := I)] at hx
  rw [← LinearMap.ker_tensorProductMk M (I := I)]
  change (1 : R ⧸ I) ⊗ₜ[R] d x = 0 at hx
  change (1 : R ⧸ I) ⊗ₜ[R] x = 0
  apply actualClosedFibreInjective_onCyclicThickening d m h n I hI
  rw [LinearMap.lTensor_tmul, hx, map_zero]

end WP.AlgebraicGeometry
