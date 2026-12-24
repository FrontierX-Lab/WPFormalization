import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineIndependence
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTableSchemeRing

/-! Every two-chart affine pencil over a complex algebra gives an actual point
of the finite multiplication-table scheme, including over infinitesimal bases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory WP.AlgebraicGeometry.CurveGenus
open Module WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

open PencilGrad.Table

variable {R D ι : Type} [CommRing R] [CommRing D] [Algebra R D]
    [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {o : ι}

namespace Homogenize

open Polynomial

variable (t : Table d R) (y : ι → D) (f : D)
    (hp : ∀ i j, ∑ z : Monomial d (d i + d j), algebraMap R D (t ⟨(i, j), z⟩) *
      (y z.val.1 * f ^ z.val.2) = y i * y j)

include hp in
theorem products (i j : ι) :
    ∑ k, evaluate f (entry t i j k) * vector d y k = vector d y i * vector d y j := by
  have he : vector d y i * vector d y j = C (y i * y j) * X ^ (d i + d j) := by
    rw [vector, vector, map_mul, pow_add, mul_mul_mul_comm]
  rw [he, ← hp, map_sum, Finset.sum_mul]
  simp only [entry, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z.val.1]
  · rw [ite_eq_left rfl, evaluate, map_mul, map_mul, map_pow, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_mul]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [mul_comm _ (vector _ _ _), ← mul_assoc, mul_left_comm (vector _ _ _),
      mul_assoc, mul_assoc, ← mul_assoc (vector _ _ _), monomial, Nat.add_sub_of_le z.property]
    rw [← mul_assoc]
    rfl
  · exact fun k _ hk => by rw [ite_eq_right (Ne.symm hk), map_zero, zero_mul]
  · simp

include hp in
theorem triple (i j k : ι) :
    (∑ l, evaluate f (∑ a, entry t i j a * entry t a k l) * vector d y l) =
      vector d y i * vector d y j * vector d y k := by
  simp only [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm, ← products t y f hp i j, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, products t y f hp]

include hp in
theorem good (b : Basis (ι × ℕ) R D) (hb : ∀ i n, b (i, n) = y i * f ^ n)
    (h₀ : y o = 1) (hd : d o = 0) : Good o t := by
  have detect (p q : ι → MvPolynomial Bool R)
      (h : ∑ i, evaluate f (p i) * vector d y i = ∑ i, evaluate f (q i) * vector d y i)
      (i : ι) : p i = q i := by
    apply sub_eq_zero.mp
    apply separates d y f b hb (fun j => p j - q j) _ i
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  have hv : vector d y o = 1 := by rw [vector, h₀, map_one, hd, pow_zero, one_mul]
  have comm (i j k : ι) : entry t i j k = entry t j i k :=
    detect _ _ (by rw [products t y f hp i j, products t y f hp j i, mul_comm]) k
  rintro (⟨i, j⟩ | (⟨i, j, k⟩ | ⟨i, j, k, l⟩))
  · rw [equation, sub_eq_zero]
    apply detect (entry t o i) (fun k => if i = k then 1 else 0) _ j
    rw [products t y f hp, hv, one_mul, Finset.sum_eq_single i]
    · simp
    · exact fun r _ hr => by rw [ite_eq_right (Ne.symm hr), map_zero, zero_mul]
    · simp
  · rw [equation, comm i j, sub_self]
  · rw [equation, sub_eq_zero]
    apply detect (fun r => ∑ a, entry t i j a * entry t a k r)
      (fun r => ∑ a, entry t j k a * entry t i a r) _ l
    rw [triple t y f hp, mul_comm _ (vector d y k), mul_comm (vector d y i),
      ← mul_assoc, mul_comm (vector d y k), ← triple t y f hp]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h : ∀ a, entry t a i r = entry t i a r := fun a => comm a i r
    simp_rw [h]

end Homogenize

namespace AffineFrame


variable {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of R)}
    {P : Coordinates X} (B : AffineFrame q P d o)

theorem good (hd : d o = 0) : Good o B.table := by
  let _ : Algebra R Γ(X, P.V) := (affineGroundConstants q P.V).hom.toAlgebra
  obtain ⟨b, hb⟩ := B.basisV
  exact Homogenize.good B.table B.y P.f B.productsV b hb B.unitV hd

variable [Algebra ℂ R]

def point (hd : d o = 0) : Coord d o →ₐ[ℂ] R := classify (B.good hd)

theorem point_apply (hd : d o = 0) (p : Index d) :
    B.point hd (universal d o p) = B.table p :=
  classify_apply (B.good hd) _

end AffineFrame

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
