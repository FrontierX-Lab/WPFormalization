import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeHessian
import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeLocalCoordinateBasis
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases

/-! The two actual derivatives of the nodal equation form coordinates near the split node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open IsLocalRing KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

/-- The coordinate derivation dual to one differential in the actual binary ambient basis. -/
def relativeNodeCoordinateDerivation {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (b : Basis (Fin 2) A Ω[A⁄R]) (i : Fin 2) : Derivation R A A :=
  (b.coord i).compDer (KaehlerDifferential.D R A)

/-- Original coordinate derivations on original coordinate functions give the exact Kronecker delta. -/
theorem relativeNodeCoordinateDerivation_apply_coordinate {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A) (hw : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (i j : Fin 2) :
    relativeNodeCoordinateDerivation b i (w j) = if i = j then 1 else 0 := by
  classical
  change b.repr (KaehlerDifferential.D R A (w j)) i = _
  rw [← hw j, Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm (a := j)]

/-- At an actual split nodal quadratic jet, the two derivatives of its defining equation have a full local ambient differential basis. -/
theorem relativeNodeCriticalDerivatives_basis {R A : Type*} [CommRing R] [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra R A] (m : Ideal R)
    (hm : m.map (algebraMap R A) ≤ maximalIdeal A)
    (b : Basis (Fin 2) A Ω[A⁄R]) (w : Fin 2 → A) (hw : ∀ i, b i = KaehlerDifferential.D R A (w i))
    (hw0 : w 0 ∈ maximalIdeal A) (hw1 : w 1 ∈ maximalIdeal A)
    (g : A) (hg : g - w 0 * w 1 ∈ m.map (algebraMap R A) ⊔ (maximalIdeal A) ^ 3) :
    ∃ B : Basis (Fin 2) A Ω[A⁄R], ∀ i,
      B i = KaehlerDifferential.D R A (relativeNodeCoordinateDerivation b i g) := by
  let κ := ResidueField A
  let p : A →ₐ[R] κ := IsScalarTower.toAlgHom R A κ
  let D := relativeNodeCoordinateDerivation b
  let : Module.Finite A Ω[A⁄R] := Module.Finite.of_basis b
  have hker : RingHom.ker p.toRingHom = maximalIdeal A := ker_residue (R := A)
  have hm' : m.map (algebraMap R A) ≤ RingHom.ker p.toRingHom := by rw [hker]; exact hm
  have hg' : g - w 0 * w 1 ∈ m.map (algebraMap R A) ⊔ (RingHom.ker p.toRingHom) ^ 3 := by
    rw [hker]
    exact hg
  have hp0 : p (w 0) = 0 := (residue_eq_zero_iff _).mpr hw0
  have hp1 : p (w 1) = 0 := (residue_eq_zero_iff _).mpr hw1
  have hD (i j : Fin 2) :
      p (D i (D j g)) = if i = j then 0 else 1 := by
    rw [relativeNodeSplitJet_secondDerivative p m hm' (D i) (D j) g (w 0) (w 1) hp0 hp1 hg']
    change p (relativeNodeCoordinateDerivation b i (w 0)) *
        p (relativeNodeCoordinateDerivation b j (w 1)) +
      p (relativeNodeCoordinateDerivation b i (w 1)) *
        p (relativeNodeCoordinateDerivation b j (w 0)) = _
    simp only [relativeNodeCoordinateDerivation_apply_coordinate b w hw]
    fin_cases i <;> fin_cases j <;> simp
  let v : Fin 2 → Ω[A⁄R] := fun i => KaehlerDifferential.D R A (D i g)
  let bv := b.baseChange κ
  have hEval (i j : Fin 2) : bv.repr ((1 : κ) ⊗ₜ[A] v j) i = if i = j then 0 else 1 := by
    change (b.baseChange κ).repr ((1 : κ) ⊗ₜ[A] v j) i = _
    rw [Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
    exact hD i j
  have hv0 : (1 : κ) ⊗ₜ[A] v 0 = bv 1 := by
    apply bv.repr.injective
    ext j
    rw [hEval, Basis.repr_self, Finsupp.single_apply]
    fin_cases j <;> simp
  have hv1 : (1 : κ) ⊗ₜ[A] v 1 = bv 0 := by
    apply bv.repr.injective
    ext j
    rw [hEval, Basis.repr_self, Finsupp.single_apply]
    fin_cases j <;> simp
  have hrange : Set.range (fun i => (1 : κ) ⊗ₜ[A] v i) = Set.range bv := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, hv0.symm⟩
      · exact ⟨0, hv1.symm⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact ⟨1, hv1⟩
      · exact ⟨0, hv0⟩
  exact relativeNodeLocalBasis_of_spans_residue b v (hrange.symm ▸ bv.span_eq)

end WP.AlgebraicGeometry
