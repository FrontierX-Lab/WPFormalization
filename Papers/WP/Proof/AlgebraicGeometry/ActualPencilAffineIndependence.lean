import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineProducts
import Mathlib.Algebra.Polynomial.Basis

/-! Homogenize a single chart inside the polynomial ring on its sections.
The power basis separates all bivariate coefficients, even over nonreduced rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module Polynomial WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Homogenize

variable {R D ι : Type} [CommRing R] [CommRing D] [Algebra R D]

abbrev Exp (ι : Type) := ι × (Bool →₀ ℕ)

def tag (d : ι → ℕ) (p : Exp ι) := d p.1 + p.2 false + p.2 true

def vector (d : ι → ℕ) (y : ι → D) (i : ι) := C (y i) * X ^ d i

def first (f : D) := C f * X

def evaluate (f : D) : MvPolynomial Bool R →ₐ[R] Polynomial D :=
  MvPolynomial.aeval (fun w => if w then X else first f)

variable (d : ι → ℕ) (y : ι → D) (f : D)

private def tagMap (p : Exp ι) := (tag d p, p.1, p.2 false)

private theorem tag_injective : Function.Injective (tagMap d) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  simp only [tagMap, tag, Prod.mk.injEq] at h
  obtain ⟨h, rfl, hu⟩ := h
  rw [hu] at h
  exact Prod.ext rfl (Finsupp.ext fun e => by cases e <;> [exact hu; exact Nat.add_left_cancel h])

theorem monomial (i : ι) (z t : ℕ) :
    vector d y i * first f ^ z * X ^ t =
      C (y i * f ^ z) * X ^ (d i + z + t) := by
  rw [vector, first, mul_pow, map_mul, map_pow, pow_add, pow_add]
  ring

variable (b : Basis (ι × ℕ) R D) (hb : ∀ i n, b (i, n) = y i * f ^ n)

include b hb in
theorem independent :
    LinearIndependent R (fun p : Exp ι => vector d y p.1 * first f ^ p.2 false * X ^ p.2 true) := by
  classical
  let w (p : Exp ι) := vector d y p.1 * first f ^ p.2 false * X ^ p.2 true
  let L (p : Exp ι) := (b.coord (p.1, p.2 false)).comp ((lcoeff D (tag d p)).restrictScalars R)
  have he (p q : Exp ι) : L p (w q) = if q = p then 1 else 0 := by
    change b.repr ((w q).coeff (tag d p)) (p.1, p.2 false) = _
    rw [show w q = C (b (q.1, q.2 false)) * X ^ tag d q from
      (monomial d y f q.1 (q.2 false) (q.2 true)).trans (by rw [hb]; rfl), coeff_C_mul_X_pow]
    split
    · next ht =>
      rw [Basis.repr_self_apply]
      have h : (q.1, q.2 false) = (p.1, p.2 false) ↔ q = p :=
        ⟨fun h => tag_injective d (Prod.ext ht.symm h), fun h => h ▸ rfl⟩
      simp only [h]
    · next ht =>
      rw [map_zero, Finsupp.zero_apply,
        ite_eq_right (fun h : q = p => ht (congrArg (tag d) h.symm))]
  apply linearIndependent_iff'.mpr
  intro S c h p hp
  have h' := congrArg (L p) h
  change L p (∑ q ∈ S, c q • w q) = L p 0 at h'
  rw [map_sum, map_zero, Finset.sum_eq_single p] at h'
  · simpa only [map_smul, he, ite_true, smul_eq_mul, mul_one] using h'
  · exact fun q _ hq => by rw [map_smul, he, ite_eq_right hq, smul_zero]
  · exact fun hn => (hn hp).elim

theorem expansion (a : Polynomial D) (p : MvPolynomial Bool R) :
    evaluate f p * a = ∑ e ∈ p.support, p.coeff e • (a * first f ^ e false * X ^ e true) := by
  conv_lhs => rw [p.as_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [evaluate, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fintype.prod_bool, Algebra.smul_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ac_rfl

include b hb in
theorem separates [Fintype ι] (p : ι → MvPolynomial Bool R)
    (h : ∑ i, evaluate f (p i) * vector d y i = 0) (i : ι) : p i = 0 := by
  classical
  let U : Finset (Exp ι) := Finset.univ ×ˢ Finset.univ.biUnion (fun j => (p j).support)
  let r (x : Exp ι) := (p x.1).coeff x.2
  have hs : ∑ x ∈ U, r x • (vector d y x.1 * first f ^ x.2 false * X ^ x.2 true) = 0 := by
    rw [← h, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [expansion]
    symm
    exact Finset.sum_subset
      (Finset.subset_biUnion_of_mem (fun j => (p j).support) (Finset.mem_univ j))
      fun e _ he => by simp [MvPolynomial.notMem_support_iff.mp he]
  apply MvPolynomial.ext
  intro e
  by_cases he : e ∈ (p i).support
  · exact linearIndependent_iff'.mp (independent d y f b hb) U r hs (i, e)
      (Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, he⟩⟩)
  · exact MvPolynomial.notMem_support_iff.mp he

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Homogenize
