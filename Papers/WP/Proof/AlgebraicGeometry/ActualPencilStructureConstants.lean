import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProductTable

/-! Specializing the structure equations along an arbitrary homomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

variable [Fintype ι] [DecidableEq ι] {c : Table d R} {o : ι}
    (h : Good o c) (f : MvPolynomial Bool R →+* S)

include h in
theorem Good.left (i j : ι) : f (entry c o i j) = if i = j then 1 else 0 := by
  have e := h (.inl (i,j))
  rw [equation, sub_eq_zero] at e
  rw [e]
  split <;> simp

include h in
theorem Good.swap (i j k : ι) : f (entry c i j k) = f (entry c j i k) := by
  have e := h (.inr (.inl (i,j,k)))
  rw [equation, sub_eq_zero] at e
  rw [e]

include h in
theorem Good.assoc (i j k l : ι) :
    (∑ a, f (entry c i j a) * f (entry c a k l)) =
      ∑ b, f (entry c j k b) * f (entry c i b l) := by
  have e := h (.inr (.inr (i,j,k,l)))
  rw [equation, sub_eq_zero] at e
  simpa only [map_sum, map_mul] using congrArg f e

def mult (c : Table d R) (x y : ι → S) (k : ι) :=
  ∑ i, ∑ j, x i * y j * f (entry c i j k)

include h in
theorem Good.unit_mult (x : ι → S) :
    mult f c (fun i => if i = o then 1 else 0) x = x := by
  funext k
  rw [mult, Finset.sum_eq_single o]
  · simp [h.left, mul_ite]
  · exact fun i _ hi => by simp [hi]
  · simp

include h in
theorem Good.mult_swap (x y : ι → S) : mult f c x y = mult f c y x := by
  funext k
  rw [mult, mult, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [h.swap f i j k, mul_comm (x i)]

theorem mult_three (c : Table d R) (x y z : ι → S) (l : ι) :
    mult f c (mult f c x y) z l =
      ∑ i, ∑ j, ∑ k, (x i * y j * z k) * ∑ a, f (entry c i j a) * f (entry c a k l) := by
  simp only [mult, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext k
    rw [Finset.sum_comm]
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ac_rfl

include h in
theorem Good.mult_assoc (x y z : ι → S) :
    mult f c (mult f c x y) z = mult f c x (mult f c y z) := by
  funext l
  rw [h.mult_swap f x (mult f c y z), mult_three, mult_three]
  conv_rhs =>
    arg 2
    ext j
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [h.assoc, mul_comm (y j * z k), mul_assoc (x i) (y j)]
  have e : ∀ b, f (entry c i b l) = f (entry c b i l) := fun b => h.swap f i b l
  simp_rw [e]

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
