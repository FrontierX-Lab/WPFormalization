import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAlgebraDualSourceBaseChange

/-! The finite-dual source comparison transports over an actual
coefficient tensor ring identified with an original affine source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Algebra TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry

variable (R B S T : Type) [CommRing R] [CommRing B] [CommRing S] [CommRing T]
  [Algebra R B] [Algebra R S] [Algebra S T] [Algebra B T]
  [Module.Free R B] [Module.Finite R B]

private abbrev D := S ⊗[R] B
private abbrev M := Module.Dual R B
private abbrev N := Module.Dual S (D R B S)
private abbrev NT := Module.Dual S T

local instance transportedFiniteDualSourceModule : Module B (M R B) :=
  actualFiniteAlgebraDualModule

local instance transportedFiniteDualTensorModule : Module (D R B S) (N R B S) :=
  actualFiniteAlgebraDualModule

local instance transportedFiniteDualActualModule : Module T (NT S T) :=
  actualFiniteAlgebraDualModule

local instance transportedFiniteDualSourceAlgebra : Algebra B (D R B S) :=
  Algebra.TensorProduct.rightAlgebra

variable {R B S T}
  (e : D R B S ≃ₐ[S] T)
  (he : ∀ b : B, e ((1 : S) ⊗ₜ[R] b) = algebraMap B T b)

private def equivOnOriginalSource : D R B S ≃ₐ[B] T :=
  AlgEquiv.ofRingEquiv (R := B) (A₁ := D R B S) (A₂ := T) (f := e.toRingEquiv) he

private def transportTensor :
    T ⊗[B] M R B ≃ₗ[B] (D R B S) ⊗[B] M R B :=
  TensorProduct.congr (equivOnOriginalSource e he).symm.toLinearEquiv
    (LinearEquiv.refl B (M R B))

private def transportDual : N R B S ≃ₗ[S] NT S T :=
  LinearEquiv.arrowCongr e.toLinearEquiv (LinearEquiv.refl S S)

omit [Algebra B T] [Module.Free R B] [Module.Finite R B] in
private theorem transportDual_smul (d : D R B S) (g : N R B S) :
    transportDual e (d • g) = e d • transportDual e g := by
  apply LinearMap.ext
  intro a
  change (d • g) (e.symm a) = (e d • transportDual e g) a
  rw [actualFiniteAlgebraDualModule_smul_apply, actualFiniteAlgebraDualModule_smul_apply]
  change g (d * e.symm a) = g (e.symm (e d * a))
  rw [map_mul e.symm, AlgEquiv.symm_apply_apply]

private abbrev compareAdd :=
  (transportTensor e he).toAddEquiv.trans
    ((actualFiniteAlgebraDualSourceBaseChange R B S).toAddEquiv.trans (transportDual e).toAddEquiv)

/-- The genuine finite dual extends to the original source ring
whenever that ring is the actual coefficient tensor product, with
its original structural maps. -/
def actualFiniteAlgebraDualAffineTransport :
    T ⊗[B] M R B ≃ₗ[T] NT S T :=
  { compareAdd e he with
    map_smul' := by
      intro t x
      change compareAdd e he (t • x) = t • compareAdd e he x
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => simp only [smul_add, map_add, hx, hy]
      | tmul a f =>
        let m := actualFiniteAlgebraDualSourceBaseChange R B S
        have hT : transportTensor e he (t • (a ⊗ₜ[B] f)) =
            e.symm t • transportTensor e he (a ⊗ₜ[B] f) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul]
          change e.symm (t * a) ⊗ₜ[B] f = e.symm t • (e.symm a ⊗ₜ[B] f)
          rw [TensorProduct.smul_tmul', smul_eq_mul, map_mul e.symm]
        change transportDual e (m (transportTensor e he (t • (a ⊗ₜ[B] f)))) =
          t • transportDual e (m (transportTensor e he (a ⊗ₜ[B] f)))
        rw [hT, map_smul, transportDual_smul, AlgEquiv.apply_symm_apply] }

/-- The actual transported dual sends the original trace to the
genuine trace on the actual base-changed affine source. -/
theorem actualFiniteAlgebraDualAffineTransport_trace :
    actualFiniteAlgebraDualAffineTransport e he ((1 : T) ⊗ₜ[B] Algebra.trace R B) =
      Algebra.trace S T := by
  change transportDual e (actualFiniteAlgebraDualSourceBaseChange R B S
    (transportTensor e he ((1 : T) ⊗ₜ[B] Algebra.trace R B))) = _
  rw [transportTensor, TensorProduct.congr_tmul]
  change transportDual e (actualFiniteAlgebraDualSourceBaseChange R B S
    (e.symm 1 ⊗ₜ[B] Algebra.trace R B)) = _
  rw [map_one, actualFiniteAlgebraDualSourceBaseChange_trace]
  apply LinearMap.ext
  intro t
  change Algebra.trace S (D R B S) (e.symm t) = Algebra.trace S T t
  exact Algebra.trace_eq_of_algEquiv e.symm t

end WP.AlgebraicGeometry
