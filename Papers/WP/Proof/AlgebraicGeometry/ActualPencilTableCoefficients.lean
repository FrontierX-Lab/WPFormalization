import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineTableCriterion

/-! Reading pencil algebra identities on the affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

theorem terms_coeff (c : Table w R) (i j : ι) (z : Monomial w (w i + w j)) :
    (terms c i j z.val.1).coeff z.val.2 = c ⟨(i, j), z⟩ := by
  rw [terms_expand, finsetSum_coeff, Finset.sum_eq_single z]
  · rw [ite_eq_left rfl, coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro u _ h
    split_ifs with he
    · rw [coeff_C_mul_X_pow]
      split_ifs with hk
      · exact (h (Monomial.ext (Prod.ext he hk.symm))).elim
      rfl
    simp
  simp

theorem terms_out (c : Table w R) (i j k : ι) (n : ℕ) (h : w i + w j < w k + n) :
    (terms c i j k).coeff n = 0 := by
  rw [terms_expand, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro z _
  split_ifs with he
  · rw [coeff_C_mul_X_pow, ite_eq_right]
    intro hk
    exact h.not_ge (by rw [← he, hk]; exact z.property)
  simp

theorem terms_bound (c : Table w K) (i j k : ι) :
    Bound (w i + w j) (w k) (terms c i j k) := by
  intro h
  by_contra! hh
  exact leadingCoeff_ne_zero.mpr h (coeff_natDegree.symm.trans
    (terms_out c i j k _ (by omega)))

theorem terms_unique (c : Table w K) (i j k : ι) {p : K[X]}
    (h : Bound (w i + w j) (w k) p)
    (he : ∀ z : Monomial w (w i + w j), z.val.1 = k →
      p.coeff z.val.2 = c ⟨(i, j), z⟩) : terms c i j k = p := by
  ext n
  by_cases h' : w k + n ≤ w i + w j
  · let z : Monomial w (w i + w j) := Monomial.mk (k, n) h'
    exact (terms_coeff c i j z).trans (he z rfl).symm
  rw [terms_out c i j k n (by omega)]
  by_cases hp : p = 0
  · simp [hp]
  have := h hp
  exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

open scoped DualNumber

namespace Dual

def lift (R : Type) [CommRing R] : R[ε] →+* DualNumber (R[X]) where
  toFun z := (C z.fst, C z.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero C) (map_zero C)
  map_one' := TrivSqZeroExt.ext (map_one C) (map_zero C)
  map_add' z t := TrivSqZeroExt.ext (map_add C z.fst t.fst) (map_add C z.snd t.snd)
  map_mul' z t := TrivSqZeroExt.ext (map_mul C z.fst t.fst) (by
    change C (z.fst * t.snd + z.snd * t.fst) = C z.fst * C t.snd + C z.snd * C t.fst
    rw [map_add, map_mul, map_mul])

def rearrange (R : Type) [CommRing R] : Polynomial (R[ε]) →+* DualNumber (R[X]) :=
  eval₂RingHom (lift R) (TrivSqZeroExt.inl (X : R[X]))

theorem coeff (f : Polynomial (R[ε])) (n : ℕ) :
    ((rearrange R f).fst.coeff n, (rearrange R f).snd.coeff n) =
      ((f.coeff n).fst, (f.coeff n).snd) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Prod.mk.injEq] at hp hq
    simp only [map_add, coeff_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add,
      hp.1, hp.2, hq.1, hq.2]
  | monomial m a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, rearrange, coe_eval₂RingHom,
      eval₂_C, eval₂_X, TrivSqZeroExt.inl_pow]
    change ((C a.fst * X ^ m).coeff n, (C a.fst * 0 + C a.snd * X ^ m).coeff n) = _
    simp only [coeff_C_mul_X_pow, mul_zero, zero_add]
    split_ifs <;> rfl

theorem injective : Function.Injective (rearrange R) := by
  intro f g h
  ext1 n
  have e := (coeff f n).symm.trans ((congrArg
    (fun a : DualNumber (R[X]) => (a.fst.coeff n, a.snd.coeff n)) h).trans (coeff g n))
  exact TrivSqZeroExt.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

end Dual

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
