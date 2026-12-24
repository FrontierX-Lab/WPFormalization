import Papers.WP.Proof.AlgebraicGeometry.ActualPencilTableCoefficients

/-! Linearizing the original bivariate table equations on an affine chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

open scoped DualNumber

variable {c z : Table w R}

def Linearized (o : ι) (c z : Table w R) : Prop :=
  (∀ i j, terms z o i j = 0) ∧
    (∀ i j k, terms z i j k = terms z j i k) ∧
    ∀ i j k l, (∑ a, (terms c i j a * terms z a k l + terms z i j a * terms c a k l)) =
      ∑ a, (terms c j k a * terms z i a l + terms z j k a * terms c i a l)

namespace Dual

def pair (c z : Table w R) : Table w (R[ε]) := fun p => (c p, z p)

theorem pair_terms (i j k : ι) :
    rearrange R (terms (pair c z) i j k) = (terms c i j k, terms z i j k) := by
  have he (n : ℕ) :
      ((rearrange R (terms (pair c z) i j k)).fst.coeff n,
        (rearrange R (terms (pair c z) i j k)).snd.coeff n) =
        ((terms c i j k).coeff n, (terms z i j k).coeff n) := by
    rw [coeff]
    by_cases hn : w k + n ≤ w i + w j
    · let u : Monomial w (w i + w j) := Monomial.mk (k, n) hn
      change (((terms (pair c z) i j u.val.1).coeff u.val.2).fst,
        ((terms (pair c z) i j u.val.1).coeff u.val.2).snd) =
          ((terms c i j u.val.1).coeff u.val.2, (terms z i j u.val.1).coeff u.val.2)
      rw [terms_coeff, terms_coeff, terms_coeff]
      rfl
    rw [terms_out _ _ _ _ _ (by omega), terms_out c _ _ _ _ (by omega),
      terms_out z _ _ _ _ (by omega)]
    rfl
  exact TrivSqZeroExt.ext (Polynomial.ext fun n => congrArg Prod.fst (he n))
    (Polynomial.ext fun n => congrArg Prod.snd (he n))

private theorem prod_snd (a b : DualNumber (R[X])) :
    TrivSqZeroExt.snd (a * b) = a.fst * b.snd + a.snd * b.fst := rfl

theorem good_iff (ho : w o = 0) (hc : Good o c) :
    Good o (pair c z) ↔ Linearized o c z := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      have H := congrArg (rearrange R) (h.left (affine _) i j)
      change rearrange R (terms _ _ _ _) = _ at H
      rw [pair_terms] at H
      split_ifs at H <;> simp only [map_one, map_zero] at H <;>
        exact congrArg TrivSqZeroExt.snd H
    · intro i j k
      have H := congrArg (rearrange R) (h.swap (affine _) i j k)
      change rearrange R (terms _ _ _ _) = rearrange R (terms _ _ _ _) at H
      rw [pair_terms, pair_terms] at H
      exact congrArg TrivSqZeroExt.snd H
    intro i j k l
    have H := congrArg (rearrange R) (h.assoc (affine _) i j k l)
    change rearrange R (∑ a, terms (pair c z) i j a * terms (pair c z) a k l) =
      rearrange R (∑ a, terms (pair c z) j k a * terms (pair c z) i a l) at H
    simp only [map_sum, map_mul, pair_terms] at H
    have h' := congrArg TrivSqZeroExt.snd H
    simp only [TrivSqZeroExt.snd_sum, prod_snd] at h'
    exact h'
  intro hz
  refine good_of_terms _ ho (fun i j => ?_) (fun i j k => ?_) (fun i j k l => ?_)
  · apply injective
    rw [pair_terms, hz.1]
    have e : terms c o i j = if i = j then 1 else 0 := hc.left _ _ _
    rw [e]
    split_ifs <;> simp only [map_zero, map_one] <;> rfl
  · apply injective
    rw [pair_terms, pair_terms, hz.2.1 i j k, show terms c i j k = _ from hc.swap (affine _) i j k]
    rfl
  apply injective
  simp only [map_sum, map_mul, pair_terms]
  apply TrivSqZeroExt.ext
  · simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul]
    exact hc.assoc (affine _) _ _ _ _
  simp only [TrivSqZeroExt.snd_sum, prod_snd]
  exact hz.2.2 _ _ _ _

end Dual

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
