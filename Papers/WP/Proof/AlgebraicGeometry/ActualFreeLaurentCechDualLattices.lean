import Papers.WP.Proof.AlgebraicGeometry.ActualFreeLaurentResidueFunctionals
import Papers.WP.Proof.AlgebraicGeometry.ActualModuleLaurentResidueLattices
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The Laurent dual of the actual difference is characterized by the two
original dual chart conditions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Finsupp LaurentPolynomial
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry

variable {R J : Type} [CommRing R]

local notation "L" => (LaurentPolynomial R)
local notation "E" => (J →₀ L)
local notation "A" => (J × ℤ →₀ R)

private abbrev C := actualFreeLaurentCoefficients (R := R) (J := J)
private abbrev PS := Finsupp.supported R R {p : J × ℤ | 0 ≤ p.2}
private abbrev NS := Finsupp.supported R R {p : J × ℤ | p.2 ≤ 0}

/-- The true Laurent images of the functions on the original two charts. -/
def actualFreeLaurentPositiveLattice : Submodule R E :=
  PS.map C.symm.toLinearMap

/-- The inverse-chart lattice in the common Laurent coordinate after the
genuine transition. -/
def actualFreeLaurentNegativeLattice (g : E ≃ₗ[L] E) : Submodule R E :=
  NS.map ((g.restrictScalars R).toLinearMap.comp C.symm.toLinearMap)

private theorem coeff_shift (x : E) (i : J × ℤ) (d : ℤ) :
    C ((T d : L) • x) i = C x (i.1, i.2 - d) := by
  change ((T d : L) * x i.1).coeff i.2 = (x i.1).coeff (i.2 - d)
  rw [show i.2 = d + (i.2 - d) by omega, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_add, one_mul]
  congr 2
  omega

private theorem positive_stable :
    ∀ z ∈ actualFreeLaurentPositiveLattice (R := R) (J := J), (T 1 : L) • z ∈
      actualFreeLaurentPositiveLattice (R := R) (J := J) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨C ((T 1 : L) • C.symm x), ?_, C.symm_apply_apply _⟩
  change x ∈ Finsupp.supported R R {p : J × ℤ | 0 ≤ p.2} at hx
  change C ((T 1 : L) • C.symm x) ∈ Finsupp.supported R R {p : J × ℤ | 0 ≤ p.2}
  rw [Finsupp.mem_supported'] at hx ⊢
  intro i hi
  rw [coeff_shift, C.apply_symm_apply]
  apply hx
  change ¬ 0 ≤ i.2 - 1
  have hi' : ¬ 0 ≤ i.2 := hi
  omega

private theorem negative_stable (g : E ≃ₗ[L] E) :
    ∀ z ∈ actualFreeLaurentNegativeLattice g, (T (-1) : L) • z ∈
      actualFreeLaurentNegativeLattice g := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨C ((T (-1) : L) • C.symm x), ?_, ?_⟩
  · change x ∈ Finsupp.supported R R {p : J × ℤ | p.2 ≤ 0} at hx
    change C ((T (-1) : L) • C.symm x) ∈ Finsupp.supported R R {p : J × ℤ | p.2 ≤ 0}
    rw [Finsupp.mem_supported'] at hx ⊢
    intro i hi
    rw [coeff_shift, C.apply_symm_apply]
    apply hx
    change ¬ i.2 - (-1) ≤ 0
    have hi' : ¬ i.2 ≤ 0 := hi
    omega
  · change g (C.symm (C ((T (-1) : L) • C.symm x))) = (T (-1) : L) • g (C.symm x)
    rw [C.symm_apply_apply, map_smul]

private theorem difference_pairing (g : E ≃ₗ[L] E) (a : A)
    (x : PS) (y : NS) :
    actualLaurentCoordinateResidue a (actualTwoOpenSupportedDifference
      {p : J × ℤ | 0 ≤ p.2} {p : J × ℤ | p.2 ≤ 0}
      (actualFreeLaurentTransitionInCoefficients g) (x,y)) =
      (actualFreeLaurentFunctional a (g (C.symm y))).coeff (-1) -
        (actualFreeLaurentFunctional a (C.symm x)).coeff (-1) := by
  change actualLaurentCoordinateResidue a (-(x : A) +
    C (g (C.symm y))) = _
  have hx := actualFreeLaurentFunctional_residue a (C.symm (x : A))
  rw [C.apply_symm_apply] at hx
  rw [map_add, map_neg, ← hx, ← actualFreeLaurentFunctional_residue, sub_eq_neg_add]

/-- The true residue annihilator is exactly the set of Laurent-linear
functionals taking each original chart into its regular (dt) coefficients. -/
theorem actualFreeLaurentResidueAnnihilator_iff_dualLattices (g : E ≃ₗ[L] E) (a : A) :
    a ∈ actualLaurentCechResidueAnnihilator (actualFreeLaurentTransitionInCoefficients g) ↔
      (∀ x ∈ actualFreeLaurentPositiveLattice (R := R) (J := J),
        ∀ k < 0, (actualFreeLaurentFunctional a x).coeff k = 0) ∧
      (∀ x ∈ actualFreeLaurentNegativeLattice g,
        ∀ k ≥ -1, (actualFreeLaurentFunctional a x).coeff k = 0) := by
  rw [← actualLaurentLinearDual_positiveLattice (actualFreeLaurentFunctional a) _
      positive_stable,
    ← actualLaurentLinearDual_negativeLattice (actualFreeLaurentFunctional a) _
      (negative_stable g)]
  constructor
  · intro h
    constructor
    · rintro z ⟨x,hx,rfl⟩
      have he := h (⟨x,hx⟩, 0)
      rw [difference_pairing] at he
      change (actualFreeLaurentFunctional a (C.symm x)).coeff (-1) = 0
      simpa only [Submodule.coe_zero, map_zero, show (0 : L).coeff (-1) = 0 from rfl,
        zero_sub, neg_eq_zero] using he
    · rintro z ⟨y,hy,rfl⟩
      have he := h (0, ⟨y,hy⟩)
      rw [difference_pairing] at he
      change (actualFreeLaurentFunctional a (g (C.symm y))).coeff (-1) = 0
      simpa only [Submodule.coe_zero, map_zero, show (0 : L).coeff (-1) = 0 from rfl,
        sub_zero] using he
  · rintro ⟨hp,hn⟩ ⟨x,y⟩
    rw [difference_pairing]
    exact sub_eq_zero.mpr ((hn _ ⟨y, y.property, rfl⟩).trans
      (hp _ ⟨x, x.property, rfl⟩).symm)

/-- Both regularity conditions on an actual Laurent-linear functional in
the (dt) frame. -/
def ActualFreeLaurentFunctional_regular (g : E ≃ₗ[L] E) (ℓ : E →ₗ[L] L) : Prop :=
  (∀ x ∈ actualFreeLaurentPositiveLattice (R := R) (J := J), ∀ k < 0, (ℓ x).coeff k = 0) ∧
  (∀ x ∈ actualFreeLaurentNegativeLattice g, ∀ k ≥ -1, (ℓ x).coeff k = 0)

private theorem zero_functional : actualFreeLaurentFunctional (0 : A) = 0 := by
  apply Finsupp.lhom_ext
  intro j a
  rw [actualFreeLaurentFunctional_single, map_zero, Finsupp.zero_apply, zero_mul,
    LinearMap.zero_apply]

/-- The original Laurent residue dual vanishes exactly when its regular
Laurent-linear functionals are all zero. -/
theorem actualFreeLaurentResidueAnnihilator_subsingleton_iff [Finite J] (g : E ≃ₗ[L] E) :
    Subsingleton (actualLaurentCechResidueAnnihilator
      (actualFreeLaurentTransitionInCoefficients g)) ↔
      ∀ ℓ, ActualFreeLaurentFunctional_regular g ℓ → ℓ = 0 := by
  constructor
  · intro h ℓ hℓ
    obtain ⟨a, rfl⟩ := actualFreeLaurentFunctional_surjective ℓ
    have hA := (actualFreeLaurentResidueAnnihilator_iff_dualLattices g a).mpr hℓ
    have ha : a = 0 := congrArg Subtype.val (h.elim ⟨a, hA⟩ 0)
    rw [ha, zero_functional]
  · intro h
    refine ⟨fun a b => Subtype.ext (actualFreeLaurentFunctional_injective ?_)⟩
    have ha := (actualFreeLaurentResidueAnnihilator_iff_dualLattices g a.val).mp a.property
    have hb := (actualFreeLaurentResidueAnnihilator_iff_dualLattices g b.val).mp b.property
    exact (h _ ha).trans (h _ hb).symm

end WP.AlgebraicGeometry
