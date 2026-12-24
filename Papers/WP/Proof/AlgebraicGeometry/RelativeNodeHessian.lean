import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The mixed Hessian of the actual split nodal quadratic jet in every characteristic. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {R A K : Type*} [CommRing R] [CommRing A] [CommRing K]
variable [Algebra R A] [Algebra R K]

/-- An ambient derivation lowers the order of an ideal-power filtration by at most one. -/
theorem relativeNodeDerivation_mem_pow (D : Derivation R A A) (I : Ideal A) (n : ℕ)
    {a : A} (ha : a ∈ I ^ (n + 1)) : D a ∈ I ^ n := by
  induction n generalizing a with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha (fun u hu v hv => ?_) (fun u v hu hv => ?_)
    · rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      apply Ideal.add_mem
      · exact Ideal.mul_mem_right _ _ hu
      · rw [mul_comm v, pow_succ]
        exact Ideal.mul_mem_mul (ih hu) hv
    · rw [map_add]
      exact Ideal.add_mem _ hu hv

/-- A relative derivation preserves every ideal extended from the base. -/
theorem relativeNodeDerivation_mem_baseIdeal (D : Derivation R A A) (I : Ideal R)
    {a : A} (ha : a ∈ I.map (algebraMap R A)) : D a ∈ I.map (algebraMap R A) := by
  change a ∈ Ideal.span (algebraMap R A '' ↑I) at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rw [D.map_algebraMap]
    exact Ideal.zero_mem _
  | zero =>
    rw [map_zero]
    exact Ideal.zero_mem _
  | add x y hx hy hDx hDy =>
    rw [map_add]
    exact Ideal.add_mem _ hDx hDy
  | smul x y hy hDy =>
    rw [smul_eq_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hDy) (Ideal.mul_mem_right _ _ hy)

/-- Apart from the base ideal, the cubic error in a split node contributes zero to its evaluated first derivative. -/
theorem relativeNodeSplitJet_firstDerivative (p : A →ₐ[R] K) (m : Ideal R)
    (hm : m.map (algebraMap R A) ≤ RingHom.ker p.toRingHom) (D : Derivation R A A)
    (g u v : A) (hu : p u = 0) (hv : p v = 0)
    (hJet : g - u * v ∈ m.map (algebraMap R A) ⊔ (RingHom.ker p.toRingHom) ^ 3) :
    p (D g) = 0 := by
  let I := RingHom.ker p.toRingHom
  obtain ⟨a, ha, c, hc, hsum⟩ := Submodule.mem_sup.mp hJet
  have hDg : p (D (g - u * v)) = 0 := by
    have ha' : D a ∈ I := hm (relativeNodeDerivation_mem_baseIdeal D m ha)
    have hc' : D c ∈ I := Ideal.pow_le_self (by decide : (2 : ℕ) ≠ 0)
      (relativeNodeDerivation_mem_pow D I 2 hc)
    rw [← hsum, map_add, map_add, show p (D a) = 0 from ha', show p (D c) = 0 from hc', add_zero]
  simpa only [map_sub, D.leibniz, smul_eq_mul, map_add, map_mul, hu, hv, zero_mul,
    add_zero, sub_zero] using hDg

/-- The cross terms of the actual split quadratic jet give the complete evaluated Hessian, including in characteristic two. -/
theorem relativeNodeSplitJet_secondDerivative (p : A →ₐ[R] K) (m : Ideal R)
    (hm : m.map (algebraMap R A) ≤ RingHom.ker p.toRingHom)
    (D E : Derivation R A A) (g u v : A) (hu : p u = 0) (hv : p v = 0)
    (hJet : g - u * v ∈ m.map (algebraMap R A) ⊔ (RingHom.ker p.toRingHom) ^ 3) :
    p (D (E g)) = p (D u) * p (E v) + p (D v) * p (E u) := by
  let I := RingHom.ker p.toRingHom
  obtain ⟨a, ha, c, hc, hsum⟩ := Submodule.mem_sup.mp hJet
  have hDg : p (D (E (g - u * v))) = 0 := by
    have ha' : D (E a) ∈ I :=
      hm (relativeNodeDerivation_mem_baseIdeal D m (relativeNodeDerivation_mem_baseIdeal E m ha))
    have hc' : D (E c) ∈ I := by
      simpa only [pow_one] using
        relativeNodeDerivation_mem_pow D I 1 (relativeNodeDerivation_mem_pow E I 2 hc)
    rw [← hsum, map_add, map_add, map_add, show p (D (E a)) = 0 from ha',
      show p (D (E c)) = 0 from hc', add_zero]
  calc
    p (D (E g)) = p (D (E (u * v))) := by
      simpa only [map_sub, sub_eq_zero] using hDg
    _ = p (D u) * p (E v) + p (D v) * p (E u) := by
      simp only [E.leibniz, map_add, D.leibniz, smul_eq_mul, map_mul, hu, hv, zero_mul, zero_add]
      rw [mul_comm (p (E v)), mul_comm (p (E u))]

end WP.AlgebraicGeometry
