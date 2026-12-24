import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! The literal affine adic thickenings and their Cartesian reductions
for a fixed original scheme over a local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

variable (R : Type) [CommRing R] [IsLocalRing R]

/-- Level zero is the closed residue fibre, and each following level uses
the next power of the actual maximal ideal. -/
abbrev actualAdicQuotient (r : ℕ) := R ⧸ IsLocalRing.maximalIdeal R ^ (r + 1)

instance actualAdicQuotient_isLocalRing (r : ℕ) : IsLocalRing (actualAdicQuotient R r) := by
  let m := IsLocalRing.maximalIdeal R
  have hm : m ^ (r + 1) ≤ m := Ideal.pow_le_self (Nat.succ_ne_zero r)
  let : Nontrivial (actualAdicQuotient R r) :=
    Ideal.Quotient.nontrivial_iff.mpr (hm.trans_lt (IsLocalRing.maximalIdeal.isMaximal R).lt_top).ne
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (m ^ (r + 1))) Ideal.Quotient.mk_surjective

/-- The actual level ring has nilpotent maximal ideal, with the explicit
power given by its defining quotient. -/
theorem actualAdicQuotient_maximalIdeal_nilpotent (r : ℕ) :
    IsNilpotent (IsLocalRing.maximalIdeal (actualAdicQuotient R r)) := by
  let m := IsLocalRing.maximalIdeal R
  let f := Ideal.Quotient.mk (m ^ (r + 1))
  refine ⟨r + 1, ?_⟩
  rw [← IsLocalRing.map_maximalIdeal_of_surjective f Ideal.Quotient.mk_surjective,
    ← Ideal.map_pow f m, Ideal.zero_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

/-- The actual quotient ring map from one adic level to the preceding level. -/
abbrev actualAdicQuotient_reduction (r : ℕ) :
    actualAdicQuotient R (r + 1) →+* actualAdicQuotient R r :=
  Ideal.Quotient.factorPowSucc (IsLocalRing.maximalIdeal R) (r + 1)

theorem actualAdicQuotient_reduction_surjective (r : ℕ) :
    Function.Surjective (actualAdicQuotient_reduction R r) :=
  Ideal.Quotient.factor_surjective _

abbrev actualAdicBase (r : ℕ) :
    Spec (CommRingCat.of (actualAdicQuotient R r)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (r + 1))))

abbrev actualAdicBase_reduction (r : ℕ) :
    Spec (CommRingCat.of (actualAdicQuotient R r)) ⟶
      Spec (CommRingCat.of (actualAdicQuotient R (r + 1))) :=
  Spec.map (CommRingCat.ofHom (actualAdicQuotient_reduction R r))

theorem actualAdicBase_reduction_comp (r : ℕ) :
    actualAdicBase_reduction R r ≫ actualAdicBase R (r + 1) = actualAdicBase R r := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, Ideal.Quotient.factor_comp_mk]

/-- The actual level-zero coefficient ring is the original residue field. -/
def actualAdicQuotient_zero_residueIso : actualAdicQuotient R 0 ≃+* IsLocalRing.ResidueField R :=
  Ideal.quotEquivOfEq (by simp)

private abbrev closedBase := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))

/-- The residue-field spectrum identifies with the level-zero base over
the original affine scheme. -/
def actualAdicBase_zeroResidueIso :
    Spec (CommRingCat.of (IsLocalRing.ResidueField R)) ≅
      Spec (CommRingCat.of (actualAdicQuotient R 0)) :=
  Scheme.Spec.mapIso (actualAdicQuotient_zero_residueIso R).toCommRingCatIso.op

@[reassoc]
theorem actualAdicBase_zeroResidueIso_over :
    (actualAdicBase_zeroResidueIso R).hom ≫ actualAdicBase R 0 = closedBase R := by
  simp only [actualAdicBase_zeroResidueIso, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map,
    Quiver.Hom.unop_op]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact Ideal.quotEquivOfEq_mk (by simp) x

variable {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R))

abbrev actualAdicScheme (r : ℕ) := pullback q (actualAdicBase R r)
abbrev actualAdicScheme_toOriginal (r : ℕ) : actualAdicScheme R q r ⟶ X :=
  pullback.fst q (actualAdicBase R r)
abbrev actualAdicScheme_toBase (r : ℕ) :
    actualAdicScheme R q r ⟶ Spec (CommRingCat.of (actualAdicQuotient R r)) :=
  pullback.snd q (actualAdicBase R r)

private theorem adicPullbackFromReduction (r : ℕ) :
    IsPullback (actualAdicScheme_toOriginal R q r) (actualAdicScheme_toBase R q r) q
      (actualAdicBase_reduction R r ≫ actualAdicBase R (r + 1)) :=
  (actualAdicBase_reduction_comp R r).symm ▸ IsPullback.of_hasPullback q (actualAdicBase R r)

/-- The scheme reduction is the unique map over the original scheme and
the actual quotient transition. -/
def actualAdicScheme_reduction (r : ℕ) :
    actualAdicScheme R q r ⟶ actualAdicScheme R q (r + 1) :=
  (IsPullback.of_hasPullback q (actualAdicBase R (r + 1))).lift
    (actualAdicScheme_toOriginal R q r)
    (actualAdicScheme_toBase R q r ≫ actualAdicBase_reduction R r)
    (by rw [(adicPullbackFromReduction R q r).w, Category.assoc])

theorem actualAdicScheme_reduction_cartesian (r : ℕ) :
    IsPullback (actualAdicScheme_reduction R q r) (actualAdicScheme_toBase R q r)
      (actualAdicScheme_toBase R q (r + 1)) (actualAdicBase_reduction R r) :=
  IsPullback.of_right' (adicPullbackFromReduction R q r)
    (IsPullback.of_hasPullback q (actualAdicBase R (r + 1)))

@[reassoc]
theorem actualAdicScheme_reduction_comp_original (r : ℕ) :
    actualAdicScheme_reduction R q r ≫ actualAdicScheme_toOriginal R q (r + 1) =
      actualAdicScheme_toOriginal R q r :=
  (IsPullback.of_hasPullback q (actualAdicBase R (r + 1))).lift_fst _ _ _

private theorem closedFibre_isAdicZero :
    IsPullback (pullback.fst q (closedBase R))
      (pullback.snd q (closedBase R) ≫ (actualAdicBase_zeroResidueIso R).hom)
      q (actualAdicBase R 0) :=
  (IsPullback.of_hasPullback q (closedBase R)).of_iso (Iso.refl _) (Iso.refl _)
    (actualAdicBase_zeroResidueIso R) (Iso.refl _) (by simp) (by simp) (by simp)
    (by simpa using (actualAdicBase_zeroResidueIso_over R).symm)

/-- The actual fibre at the original local residue map is the zero level
of the original scheme's adic pullbacks. -/
def actualAdicScheme_zeroResidueIso : pullback q (closedBase R) ≅ actualAdicScheme R q 0 :=
  (closedFibre_isAdicZero R q).isoPullback

@[reassoc]
theorem actualAdicScheme_zeroResidueIso_toOriginal :
    (actualAdicScheme_zeroResidueIso R q).hom ≫ actualAdicScheme_toOriginal R q 0 =
      pullback.fst q (closedBase R) :=
  (closedFibre_isAdicZero R q).isoPullback_hom_fst

end WP.AlgebraicGeometry
