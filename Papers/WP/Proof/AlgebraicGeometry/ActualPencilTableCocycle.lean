import Papers.WP.Proof.AlgebraicGeometry.ActualPencilLinearizedTable

/-! The coefficient equations are exactly the cocycle identity on the actual algebra. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

variable {B : Type} [CommRing B] [Algebra K[X] B] (b : Basis ι K[X] B)
    (f : B →ₗ[K[X]] B →ₗ[K[X]] B)

omit [Fintype ι] [DecidableEq ι] in
private theorem cycle_of_basis [Finite ι]
    (h₁ : ∀ i, f 1 (b i) = 0)
    (hs : ∀ i j, f (b i) (b j) = f (b j) (b i))
    (ha : ∀ i j k, f (b i * b j) (b k) + f (b i) (b j) * b k =
      f (b i) (b j * b k) + b i * f (b j) (b k)) :
    f ∈ cycles K[X] B := by
  let _ := Fintype.ofFinite ι
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, h₁, smul_zero, Finset.sum_const_zero]
  · intro x y
    rw [← b.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hs i j)
  intro x y z
  rw [← b.sum_repr x]
  simp only [Finset.sum_mul, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ • ·) ?_
  rw [← b.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  rw [← b.sum_repr z]
  simp only [Finset.mul_sum, map_sum, map_smul, mul_smul_comm,
    ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ • ·) (ha i j k)

variable {c z : Table w K}
    (ho : b o = 1) (hb : ∀ i j k, b.repr (b i * b j) k = terms c i j k)
    (hf : ∀ i j k, b.repr (f (b i) (b j)) k = terms z i j k)

include hb hf in
private theorem assoc_iff (i j k l : ι) :
    b.repr (f (b i * b j) (b k) + f (b i) (b j) * b k) l =
      b.repr (f (b i) (b j * b k) + b i * f (b j) (b k)) l ↔
    (∑ a, (terms c i j a * terms z a k l + terms z i j a * terms c a k l)) =
      ∑ a, (terms c j k a * terms z i a l + terms z j k a * terms c i a l) := by
  conv_lhs =>
    rw [← b.sum_repr (b i * b j), ← b.sum_repr (f (b i) (b j)),
      ← b.sum_repr (b j * b k), ← b.sum_repr (f (b j) (b k))]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_add, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul, hb, hf, Finset.sum_add_distrib]

include ho hb hf in
theorem cycle_iff : f ∈ cycles K[X] B ↔ Linearized o c z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      rw [← hf, ho, h.1, map_zero]
      rfl
    · intro i j k
      rw [← hf, ← hf, h.2.1 (b i) (b j)]
    intro i j k l
    apply (assoc_iff b f hb hf i j k l).mp
    rw [h.2.2]
  rintro ⟨h₁, hs, ha⟩
  apply cycle_of_basis b
  · intro i
    apply b.repr.injective
    ext1 j
    rw [← ho, hf, h₁, map_zero]
    rfl
  · intro i j
    apply b.repr.injective
    ext1 k
    rw [hf, hf, hs i j k]
  intro i j k
  apply b.repr.injective
  ext1 l
  exact (assoc_iff b f hb hf i j k l).mpr (ha i j k l)

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
