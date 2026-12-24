import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineTableReduction

/-! A common multiplication table identifies the affine chart algebras by
sending the primitive vectors and the pencil coordinate to their counterparts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Module
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Chart

variable {R A D ι : Type} [CommRing R] [CommRing A] [CommRing D]
    [Algebra R A] [Algebra R D] {d : ι → ℕ} {o : ι} {x : ι → A} {y : ι → D} {g : A} {f : D}
    (a : Basis (ι × ℕ) R A) (b : Basis (ι × ℕ) R D)
    (ha : ∀ i n, a (i, n) = x i * g ^ n) (hb : ∀ i n, b (i, n) = y i * f ^ n)

include a ha in
theorem ext (u v : A →ₐ[R] D) (hg : u g = v g) (hx : ∀ i, u (x i) = v (x i)) :
    u = v := by
  have h : u.toLinearMap = v.toLinearMap := by
    apply a.ext
    rintro ⟨i, n⟩
    change u (a (i, n)) = v (a (i, n))
    rw [ha, map_mul, map_pow, map_mul, map_pow, hg, hx]
  exact AlgHom.ext fun z => LinearMap.congr_fun h z

include a ha b hb in
theorem compare [Fintype ι] (t : Table d R) (e : ∀ i j, Monomial d (d i + d j) → ℕ)
    (hx : x o = 1) (hy : y o = 1)
    (h₁ : ∀ i j, ∑ z : Monomial d (d i + d j), t ⟨(i, j), z⟩ • a (z.val.1, e i j z) =
      x i * x j)
    (h₂ : ∀ i j, ∑ z : Monomial d (d i + d j), t ⟨(i, j), z⟩ • b (z.val.1, e i j z) =
      y i * y j) :
    ∃ E : A ≃ₐ[R] D, E g = f ∧ ∀ i, E (x i) = y i := by
  let l := a.equiv b (Equiv.refl _)
  have he (i n) : l (a (i, n)) = b (i, n) := Basis.equiv_apply _ _ _ _
  have hv (i) : l (x i) = y i := by simpa only [ha, hb, pow_zero, mul_one] using he i 0
  have hg : l g = f := by simpa only [ha, hb, hx, hy, pow_one, one_mul] using he o 1
  have hpow (u : A) (n : ℕ) : l (u * g ^ n) = l u * f ^ n := by
    have h : l.toLinearMap.comp (LinearMap.mulRight R (g ^ n)) =
        (LinearMap.mulRight R (f ^ n)).comp l.toLinearMap := by
      apply a.ext
      rintro ⟨i, m⟩
      change l (a (i, m) * g ^ n) = l (a (i, m)) * f ^ n
      rw [he, ha, hb, mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← ha, ← hb, he]
    exact LinearMap.congr_fun h u
  have hm (i j : ι) : l (x i * x j) = y i * y j := by
    rw [← h₁, ← h₂, map_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [map_smul, he]
  have hp (u v : A) : l (u * v) = l u * l v := by
    have h : (LinearMap.mul R A).compr₂ l.toLinearMap =
        ((LinearMap.mul R D).comp l.toLinearMap).compl₂ l.toLinearMap := by
      apply a.ext
      rintro ⟨i, n⟩
      apply a.ext
      rintro ⟨j, m⟩
      change l (a (i, n) * a (j, m)) = l (a (i, n)) * l (a (j, m))
      rw [he, he, ha, ha, hb, hb, mul_mul_mul_comm, mul_mul_mul_comm (y i), ← pow_add,
        ← pow_add, hpow, hm]
    exact DFunLike.congr_fun (LinearMap.congr_fun h u) v
  have h1 : l 1 = 1 := by rw [← hx, hv, hy]
  exact ⟨AlgEquiv.ofLinearEquiv l h1 hp, hg, hv⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Chart
