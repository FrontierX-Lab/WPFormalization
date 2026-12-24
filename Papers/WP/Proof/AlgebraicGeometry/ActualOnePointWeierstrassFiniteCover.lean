import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower

/-! The finite free algebra of the two Weierstrass power equations. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves

open Polynomial

variable {R : Type*} [CommRing R]

def actualWeierstrassFourthPolynomial (a : R) : Polynomial R := X ^ 4 - C a

abbrev ActualWeierstrassFourthRoot (a : R) :=
  AdjoinRoot (actualWeierstrassFourthPolynomial a)

def actualWeierstrassSixthPolynomial (a b : R) : Polynomial (ActualWeierstrassFourthRoot a) :=
  X ^ 6 - C (algebraMap R (ActualWeierstrassFourthRoot a) b)

/-- The coefficient cover obtained by adjoining the two actual power roots. -/
abbrev ActualWeierstrassPowerCover (a b : R) :=
  AdjoinRoot (actualWeierstrassSixthPolynomial a b)

private theorem adjoinRoot_power_sub_constant (c : R) (n : ℕ) :
    (AdjoinRoot.root (X ^ n - C c)) ^ n = AdjoinRoot.of (X ^ n - C c) c := by
  let p : R[X] := X ^ n - C c
  have h : AdjoinRoot.mk p (X ^ n - C c) = 0 := (AdjoinRoot.mk_eq_zero (f := p)).2 dvd_rfl
  rw [map_sub, map_pow] at h
  exact sub_eq_zero.mp h

theorem actualWeierstrassPowerCover_fourth (a b : R) :
    (algebraMap (ActualWeierstrassFourthRoot a) (ActualWeierstrassPowerCover a b)
      (AdjoinRoot.root (actualWeierstrassFourthPolynomial a))) ^ 4 =
        algebraMap R (ActualWeierstrassPowerCover a b) a := by
  rw [IsScalarTower.algebraMap_apply R (ActualWeierstrassFourthRoot a)
    (ActualWeierstrassPowerCover a b), ← map_pow]
  exact congrArg (algebraMap (ActualWeierstrassFourthRoot a) (ActualWeierstrassPowerCover a b))
    (adjoinRoot_power_sub_constant a 4)

theorem actualWeierstrassPowerCover_sixth (a b : R) :
    (AdjoinRoot.root (actualWeierstrassSixthPolynomial a b)) ^ 6 =
      algebraMap R (ActualWeierstrassPowerCover a b) b := by
  rw [IsScalarTower.algebraMap_apply R (ActualWeierstrassFourthRoot a)
    (ActualWeierstrassPowerCover a b)]
  exact adjoinRoot_power_sub_constant (algebraMap R (ActualWeierstrassFourthRoot a) b) 6

variable [Nontrivial R]

/-- The two monic power equations give the finite free basis of the cover. -/
def actualWeierstrassPowerCover_basis (a b : R) :
    Module.Basis (Fin 4 × Fin 6) R (ActualWeierstrassPowerCover a b) := by
  have hMonic₄ : (actualWeierstrassFourthPolynomial a).Monic :=
    monic_X_pow_sub_C a (by decide : (4 : ℕ) ≠ 0)
  have hDeg₄ : (actualWeierstrassFourthPolynomial a).natDegree = 4 :=
    natDegree_X_pow_sub_C
  haveI : Nontrivial (ActualWeierstrassFourthRoot a) := by
    apply (AdjoinRoot.nontrivial_iff_of_monic hMonic₄).2
    rw [actualWeierstrassFourthPolynomial, degree_X_pow_sub_C (by decide : 0 < (4 : ℕ))]
    norm_num
  have hMonic₆ : (actualWeierstrassSixthPolynomial a b).Monic :=
    monic_X_pow_sub_C _ (by decide : (6 : ℕ) ≠ 0)
  have hDeg₆ : (actualWeierstrassSixthPolynomial a b).natDegree = 6 :=
    natDegree_X_pow_sub_C
  exact ((AdjoinRoot.powerBasisAux' hMonic₄).smulTower
    (AdjoinRoot.powerBasisAux' hMonic₆)).reindex (Equiv.prodCongr (finCongr hDeg₄) (finCongr hDeg₆))

theorem actualWeierstrassPowerCover_finrank (a b : R) :
    Module.finrank R (ActualWeierstrassPowerCover a b) = 24 := by
  rw [Module.finrank_eq_card_basis (actualWeierstrassPowerCover_basis a b),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end WP.AlgebraicGeometry.MarkedCurves
