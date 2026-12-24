import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Detection of sections over a nonreduced base by reduction to integral bases. -/

noncomputable section
set_option autoImplicit false

open TensorProduct

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [IsNoetherianRing R] [AddCommGroup A] [Module R A]
    {ι : Type} {B : ι → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    [∀ i, Module.Flat R (B i)] (f : ∀ i, A →ₗ[R] B i)

omit [IsNoetherianRing R] [∀ i, Module.Flat R (B i)] in
private theorem tensor_square {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (u : M →ₗ[R] N) (x : M ⊗[R] A) (i : ι) :
    (f i).lTensor N (u.rTensor A x) = u.rTensor (B i) ((f i).lTensor M x) := by
  change ((f i).lTensor N ∘ₗ u.rTensor A) x = (u.rTensor (B i) ∘ₗ (f i).lTensor M) x
  rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

set_option maxHeartbeats 1200000 in
-- The prime filtration step compares two tensor squares in the same exact sequence.
/-- If a family of maps into flat modules detects sections over every prime
quotient, it detects them after tensoring with any finite coefficient module. -/
theorem actualJointInjection_tensor_of_primeQuotients
    (hp : ∀ (p : PrimeSpectrum R) (x : (R ⧸ p.asIdeal) ⊗[R] A),
      (∀ i, (f i).lTensor (R ⧸ p.asIdeal) x = 0) → x = 0)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∀ x : M ⊗[R] A, (∀ i, (f i).lTensor M x = 0) → x = 0 := by
  induction ‹Module.Finite R M› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime R with
  | subsingleton N =>
    exact fun _ _ => Subsingleton.elim _ _
  | quotient N p e =>
    intro x hx
    apply (e.rTensor A).injective
    rw [map_zero]
    apply hp p
    intro i
    change (f i).lTensor _ (e.toLinearMap.rTensor A x) = 0
    rw [tensor_square, hx, map_zero]
  | exact L M N u v hu hv he hL hN =>
    intro x hx
    have hzero : v.rTensor A x = 0 := by
      apply hN
      intro i
      rw [tensor_square, hx, map_zero]
    obtain ⟨y, rfl⟩ := (rTensor_exact A he hv x).mp hzero
    suffices y = 0 by rw [this, map_zero]
    apply hL
    intro i
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := B i) u hu
    rw [map_zero, ← tensor_square, hx]

/-- In particular the original maps detect equality, including on nilpotents. -/
theorem actualJointInjection_of_primeQuotients
    (hp : ∀ (p : PrimeSpectrum R) (x : (R ⧸ p.asIdeal) ⊗[R] A),
      (∀ i, (f i).lTensor (R ⧸ p.asIdeal) x = 0) → x = 0)
    {x y : A} (h : ∀ i, f i x = f i y) : x = y := by
  have ht : (1 : R) ⊗ₜ[R] (x - y) = 0 := by
    apply actualJointInjection_tensor_of_primeQuotients f hp R
    intro i
    rw [LinearMap.lTensor_tmul, map_sub, h, sub_self, tmul_zero]
  have hz := congrArg (TensorProduct.lid R A) ht
  rw [TensorProduct.lid_tmul, one_smul, map_zero] at hz
  exact sub_eq_zero.mp hz

end WP.AlgebraicGeometry
