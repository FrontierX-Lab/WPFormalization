import Papers.WP.Proof.AlgebraicGeometry.RelativeNodeBasisOnPrincipalOpen
import Mathlib.RingTheory.Etale.Kaehler

/-! The actual linear factors of the nodal quadratic keep a full residue differential basis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Algebra KaehlerDifferential Module TensorProduct

namespace WP.AlgebraicGeometry

set_option maxHeartbeats 500000 in
/-- The two factors preserve a full residue basis when their off-diagonal coefficient vanishes and the chosen root is a unit. -/
theorem relativeNodeFactoredCoordinateBasis_residue
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (q : Ideal A) [q.IsPrime] (b : Basis (Fin 2) A Ω[A⁄R])
    (u v a c : A) (hu : u ∈ q) (hv : v ∈ q) (ha : a ∈ q) (hc : c ∈ q) (t : Aˣ)
    (hBu : b 0 = KaehlerDifferential.D R A u) (hBv : b 1 = KaehlerDifferential.D R A v) :
    let U := u + (↑t⁻¹ : A) * c * v
    let V := a * u + (t : A) * v
    let coord : Fin 2 → A := Fin.cases U (fun _ => V)
    Submodule.span q.ResidueField (Set.range fun i => (1 : q.ResidueField) ⊗ₜ[A]
      KaehlerDifferential.D R A (coord i)) = ⊤ := by
  intro U V coord
  let K := q.ResidueField
  let p := algebraMap A K
  let L := TensorProduct.mk A K Ω[A⁄R] 1
  let D := KaehlerDifferential.D R A
  let B := b.baseChange K
  have pZero (x : A) (hx : x ∈ q) : p x = 0 :=
    (RingHom.mem_ker.mp ((Ideal.ker_algebraMap_residueField q).symm ▸ hx))
  have hProduct (x y : A) : L (D (x * y)) = p x • L (D y) + p y • L (D x) := by
    rw [D.leibniz, map_add, map_smul, map_smul, algebraMap_smul, algebraMap_smul]
  have hU : (1 : K) ⊗ₜ[A] D (coord 0) = B 0 := by
    change L (D (u + (↑t⁻¹ : A) * c * v)) = B 0
    rw [map_add, map_add, hProduct, map_mul, pZero c hc, pZero v hv, mul_zero, zero_smul, zero_smul,
      add_zero, add_zero]
    rw [show B 0 = (1 : K) ⊗ₜ[A] b 0 from Basis.baseChange_apply K b 0, hBu]
    rfl
  have hV : (1 : K) ⊗ₜ[A] D (coord 1) = p t • B 1 := by
    change L (D (a * u + (t : A) * v)) = p t • B 1
    rw [map_add, map_add, hProduct, hProduct, pZero a ha, pZero u hu, pZero v hv,
      zero_smul, zero_smul, zero_smul, add_zero, zero_add]
    rw [show B 1 = (1 : K) ⊗ₜ[A] b 1 from Basis.baseChange_apply K b 1, hBv]
    rfl
  rw [← top_le_iff, ← B.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact Submodule.subset_span ⟨0, hU⟩
  · have hUnit : IsUnit (p t) := (Units.isUnit t).map p
    apply (Submodule.smul_mem_iff_of_isUnit _ hUnit).mp
    exact Submodule.subset_span ⟨1, hV⟩

end WP.AlgebraicGeometry
