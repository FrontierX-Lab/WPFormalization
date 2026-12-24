import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFrame
import Mathlib.Algebra.MvPolynomial.Eval

/-! Coefficients in the finite homogeneous pencil basis.
The equations take values in the polynomial ring in the two pencil variables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

open MvPolynomial

variable {ι : Type} {d : ι → ℕ} {R S : Type} [CommRing R] [CommRing S]

abbrev Index (d : ι → ℕ) := Σ p : ι × ι, Monomial d (d p.1 + d p.2)
abbrev Table (d : ι → ℕ) (R : Type) := Index d → R

namespace Table

variable [Fintype ι] [DecidableEq ι]

def entry (c : Table d R) (i j k : ι) : MvPolynomial Bool R :=
  ∑ z : Monomial d (d i + d j), if z.val.1 = k then
    C (c ⟨(i,j),z⟩) * X false ^ z.val.2 * X true ^ (d i + d j - (d z.val.1 + z.val.2))
  else 0

abbrev Test (ι : Type) := (ι × ι) ⊕ (ι × ι × ι) ⊕ (ι × ι × ι × ι)

def equation (o : ι) (c : Table d R) : Test ι → MvPolynomial Bool R
  | .inl (i,j) => entry c o i j - if i = j then 1 else 0
  | .inr (.inl (i,j,k)) => entry c i j k - entry c j i k
  | .inr (.inr (i,j,k,l)) =>
      (∑ a, entry c i j a * entry c a k l) - ∑ b, entry c j k b * entry c i b l

def Good (o : ι) (c : Table d R) : Prop := ∀ t, equation o c t = 0

theorem entry_map (f : R →+* S) (c : Table d R) (i j k : ι) :
    map f (entry c i j k) = entry (d := d) (f ∘ c) i j k := by
  simp [entry, map_sum, apply_ite]

theorem equation_map (f : R →+* S) (o : ι) (c : Table d R) (t : Test ι) :
    map f (equation o c t) = equation (d := d) o (f ∘ c) t := by
  rcases t with ⟨i, j⟩ | (⟨i, j, k⟩ | ⟨i, j, k, l⟩) <;>
    simp only [equation, map_sub, entry_map, map_sum, map_mul]
  split <;> simp

theorem Good.map {o : ι} {c : Table d R} (h : Good o c) (f : R →+* S) :
    Good (d := d) o (f ∘ c) := by
  intro t
  rw [← equation_map, h t, map_zero]

end Table

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
