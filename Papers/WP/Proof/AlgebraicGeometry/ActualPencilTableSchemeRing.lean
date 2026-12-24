import Papers.WP.Proof.AlgebraicGeometry.ActualPencilProductTable
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-! An affine parameter scheme for homogeneous free algebras over a pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Table

variable [Fintype ι] [DecidableEq ι]

abbrev Ambient (d : ι → ℕ) := MvPolynomial (Index d) ℂ

def conditionIdeal (d : ι → ℕ) (o : ι) : Ideal (Ambient d) :=
  Ideal.span (Set.range fun p : Test ι × (Bool →₀ ℕ) =>
    (equation (d := d) o (X (R := ℂ)) p.1).coeff p.2)

abbrev Coord (d : ι → ℕ) (o : ι) := Ambient d ⧸ conditionIdeal d o

theorem finiteType (d : ι → ℕ) (o : ι) : Algebra.FiniteType ℂ (Coord d o) :=
  Algebra.FiniteType.quotient _ _

theorem factors [Algebra ℂ R] (o : ι) (f : Ambient d →ₐ[ℂ] R) :
    conditionIdeal d o ≤ RingHom.ker f.toRingHom ↔ Good (d := d) o (f ∘ X) := by
  rw [conditionIdeal, Ideal.span_le]
  constructor
  · intro h t
    rw [show (⇑f ∘ X) = (⇑f.toRingHom ∘ X) from rfl, ← equation_map]
    apply MvPolynomial.ext
    intro b
    rw [coeff_map, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    exact h ⟨(t, b), rfl⟩
  · rintro h _ ⟨⟨t,b⟩, rfl⟩
    change f.toRingHom ((equation (d := d) o X t).coeff b) = 0
    rw [← coeff_map, equation_map, show equation (d := d) o (⇑f.toRingHom ∘ X) t = 0 from h t,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

def universal (d : ι → ℕ) (o : ι) : Table d (Coord d o) :=
  Ideal.Quotient.mk (conditionIdeal d o) ∘ X

theorem universal_good (d : ι → ℕ) (o : ι) : Good o (universal d o) := by
  apply (factors o (Ideal.Quotient.mkₐ ℂ (conditionIdeal d o))).mp
  exact fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h

variable [Algebra ℂ R] {o : ι}

def classify {c : Table d R} (h : Good o c) : Coord d o →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ _ (aeval c) (by
    have hf : conditionIdeal d o ≤ RingHom.ker (aeval c).toRingHom :=
      (factors o (aeval c)).mpr (by simpa [Function.comp_def] using h)
    exact fun _ ha => hf ha)

theorem classify_apply {c : Table d R} (h : Good o c) (p : Index d) :
    classify h (universal d o p) = c p := aeval_X c p

theorem unique {f g : Coord d o →ₐ[ℂ] R}
    (h : ∀ p, f (universal d o p) = g (universal d o p)) : f = g :=
  Ideal.Quotient.algHom_ext ℂ (MvPolynomial.algHom_ext h)

def points (d : ι → ℕ) (o : ι) (R : Type) [CommRing R] [Algebra ℂ R] :
    (Coord d o →ₐ[ℂ] R) ≃ {c : Table d R // Good o c} where
  toFun f := ⟨f ∘ universal d o, (universal_good d o).map f.toRingHom⟩
  invFun c := classify c.2
  left_inv _ := unique (classify_apply _)
  right_inv c := Subtype.ext (funext (classify_apply c.2))

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
