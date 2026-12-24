import Papers.WP.Proof.AlgebraicGeometry.ActualClosedFibreInjectivityAtPrimes
import Mathlib.RingTheory.Filtration

/-! Finite coefficient directions in degree zero of an augmented complex. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R M N P : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup P] [Module R M] [Module R N] [Module R P]

private theorem changeCoefficients {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (u : A →ₗ[R] B) (d : M →ₗ[R] N) (x : A ⊗[R] M) :
    d.lTensor B (u.rTensor M x) = u.rTensor N (d.lTensor A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R P]

/-- The finite coefficient of a cochain lying in every power vanishes, even for an
infinite module of cochains. -/
theorem actualQuotientFiniteCoefficient_eq_zero (p : M →ₗ[R] P) (m : Ideal R) [m.IsMaximal]
    (q : Ideal R) (z : (R ⧸ q) ⊗[R] M)
    (h : ∀ n : ℕ, z ∈ m ^ n • (⊤ : Submodule R ((R ⧸ q) ⊗[R] M))) :
    p.lTensor (R ⧸ q) z = 0 := by
  let e := (quotTensorEquivQuotSMul P q).symm
  let : Module.Finite R ((R ⧸ q) ⊗[R] P) := Module.Finite.of_surjective e.toLinearMap e.surjective
  have hmem : p.lTensor (R ⧸ q) z ∈
      (⨅ n : ℕ, m ^ n • ⊤ : Submodule R ((R ⧸ q) ⊗[R] P)) := by
    rw [Submodule.mem_iInf]
    intro n
    exact Submodule.smul_top_le_comap_smul_top (m ^ n) (p.lTensor (R ⧸ q)) (h n)
  rw [m.iInf_pow_smul_eq_bot_of_isLocalRing (inferInstance : m.IsMaximal).ne_top] at hmem
  exact hmem

/-- A closed-fibre injection propagates to a prime fibre if the kernel in that fibre
is already detected by finite coefficient directions. In an augmented Čech complex
these directions can be the principal parts of the added poles. -/
theorem actualClosedFibreInjective_residue_of_finiteCoefficients
    [Module.Flat R M] [Module.Flat R N] (d : M →ₗ[R] N) (p : M →ₗ[R] P)
    (m : Ideal R) [m.IsMaximal] (h : Function.Injective (d.lTensor (R ⧸ m)))
    (q : Ideal R) [q.IsPrime]
    (hcoeff : ∀ z : q.ResidueField ⊗[R] M, d.lTensor q.ResidueField z = 0 →
      p.lTensor q.ResidueField z = 0 → z = 0) :
    Function.Injective (d.lTensor q.ResidueField) := by
  apply actualClosedFibreInjective_residue_of_separatedCycles d m h q
  intro z hz hm
  let u := (IsScalarTower.toAlgHom R (R ⧸ q) q.ResidueField).toLinearMap
  have hu : Function.Injective u := IsFractionRing.injective (R ⧸ q) q.ResidueField
  apply Module.Flat.rTensor_preserves_injective_linearMap (M := M) u hu
  rw [map_zero]
  apply hcoeff
  · rw [changeCoefficients, hz, map_zero]
  · rw [changeCoefficients, actualQuotientFiniteCoefficient_eq_zero p m q z hm, map_zero]

end WP.AlgebraicGeometry
