import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCechTripleGrounds

/-! Normalize each actual triple scalar extension with the free scalar
factors displayed in their original order. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped TensorProduct

namespace WP.AlgebraicGeometry.AffineDescent.AffineCech

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

local notation "T₁" => S ⊗[R] (S ⊗[R] S)
local notation "T₂" => MiddleTripleScalarRing R S
local notation "T₃" => LastTripleScalarRing R S

/-- Normalize coefficients based on the first literal scalar leg of the triple overlap. -/
def normalizeTripleFirst : T₁ ⊗[S] A ≃ₐ[R] S ⊗[R] (S ⊗[R] A) :=
  ((Algebra.TensorProduct.comm S T₁ A).restrictScalars R).trans
    (((Algebra.TensorProduct.cancelBaseChange R S S A (S ⊗[R] S)).restrictScalars R).trans
      ((Algebra.TensorProduct.comm R A (S ⊗[R] S)).trans
        (Algebra.TensorProduct.assoc R R R S S A)))

/-- Normalize coefficients based on the second literal scalar leg of the triple overlap. -/
def normalizeTripleMiddle : T₂ ⊗[S] A ≃ₐ[R] S ⊗[R] (S ⊗[R] A) :=
  ((Algebra.TensorProduct.congr (middleTripleOverFirst R S)
    (AlgEquiv.refl : A ≃ₐ[S] A)).restrictScalars R).trans normalizeTripleFirst

/-- Normalize coefficients based on the third literal scalar leg of the triple overlap. -/
def normalizeTripleLast : T₃ ⊗[S] A ≃ₐ[R] S ⊗[R] (S ⊗[R] A) :=
  ((Algebra.TensorProduct.congr (lastTripleOverFirst R S)
    (AlgEquiv.refl : A ≃ₐ[S] A)).restrictScalars R).trans normalizeTripleFirst

/-- The first displayed scalar acts on the original coefficient. -/
theorem normalizeTripleFirst_tmul (s t u : S) (x : A) :
    normalizeTripleFirst (R := R) (S := S) (A := A) ((s ⊗ₜ[R] (t ⊗ₜ[R] u)) ⊗ₜ[S] x) =
      t ⊗ₜ[R] (u ⊗ₜ[R] (s • x)) := by
  unfold normalizeTripleFirst
  simp only [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, Algebra.TensorProduct.comm_tmul,
    Algebra.TensorProduct.cancelBaseChange_tmul, Algebra.TensorProduct.assoc_tmul]

/-- The middle displayed scalar acts on the original coefficient. -/
theorem normalizeTripleMiddle_tmul (s t u : S) (x : A) :
    normalizeTripleMiddle (R := R) (S := S) (A := A) ((show T₂ from s ⊗ₜ[R] (t ⊗ₜ[R] u)) ⊗ₜ[S] x) =
      s ⊗ₜ[R] (u ⊗ₜ[R] (t • x)) := by
  let E := normalizeTripleFirst (R := R) (S := S) (A := A)
  change E ((middleTripleOverFirst R S (show T₂ from s ⊗ₜ[R] (t ⊗ₜ[R] u))) ⊗ₜ[S] x) = _
  exact (congrArg (fun k : T₁ => E (k ⊗ₜ[S] x)) (middleTripleOverFirst_tmul R S s t u)).trans
    (normalizeTripleFirst_tmul (R := R) t s u x)

/-- The last displayed scalar acts on the original coefficient. -/
theorem normalizeTripleLast_tmul (s t u : S) (x : A) :
    normalizeTripleLast (R := R) (S := S) (A := A) ((show T₃ from s ⊗ₜ[R] (t ⊗ₜ[R] u)) ⊗ₜ[S] x) =
      s ⊗ₜ[R] (t ⊗ₜ[R] (u • x)) := by
  let E := normalizeTripleFirst (R := R) (S := S) (A := A)
  change E ((lastTripleOverFirst R S (show T₃ from s ⊗ₜ[R] (t ⊗ₜ[R] u))) ⊗ₜ[S] x) = _
  exact (congrArg (fun k : T₁ => E (k ⊗ₜ[S] x)) (lastTripleOverFirst_tmul R S s t u)).trans
    (normalizeTripleFirst_tmul (R := R) u s t x)

end WP.AlgebraicGeometry.AffineDescent.AffineCech
