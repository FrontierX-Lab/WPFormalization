import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The three marked residue coordinates on the common finite and infinity
charts of the original glued conic family. -/

set_option autoImplicit false

namespace WP.Geometry.GlobalConormal

variable {R : Type} [CommRing R]

/-- The coordinate changes reorder the three residues without a sign change. -/
def originalLogResidueIndex (i j : Fin 3) : Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2]] i j

/-- Ordered logarithmic coordinate forms on the original homogeneous conic. -/
def originalLogResidueValues (t x y z : R) : Fin 3 → R :=
  ![x + y - (t + 1) * z, x - t * z, x - z]

/-- Ordinary finite coordinate with the two marks at zero and one. -/
def commonFiniteLogResidueValues (t u : R) : Fin 3 → R :=
  ![(u - t) * (u - 1), u * (u - t), u * (u - 1)]

/-- Reciprocal coordinate on the common neighborhood of infinity. -/
def commonInfinityLogResidueValues (t v : R) : Fin 3 → R :=
  ![(1 - t * v) * (1 - v), 1 - t * v, 1 - v]

/-- The three actual normalized finite coordinates give the same ordered
homogeneous residue tuple after multiplication by a unit. -/
theorem originalLogResidue_finite
    (t w : Rˣ) (hw : w.val = 1 - t.val) (u : R) (i j : Fin 3) :
    let c := ![t.val, (t⁻¹).val, w.val] i
    let s := ![u * (t⁻¹).val, u, (1 - u) * (w⁻¹).val] i
    let k := ![t.val, t.val, w.val] i
    k * originalLogResidueValues c (c * s ^ 2) 1 s (originalLogResidueIndex i j) =
      commonFiniteLogResidueValues t.val u j := by
  have ht : t.val * (t⁻¹).val = 1 := t.val_inv
  have hW : w.val * (w⁻¹).val = 1 := w.val_inv
  have hf (c s : R) :
      originalLogResidueValues c (c * s ^ 2) 1 s =
        ![(s - 1) * (c * s - 1), (c * s) * (s - 1), (c * s - 1) * s] := by
    funext l
    fin_cases l <;> dsimp [originalLogResidueValues] <;> ring
  let c : R := ![t.val, (t⁻¹).val, w.val] i
  let s : R := ![u * (t⁻¹).val, u, (1 - u) * (w⁻¹).val] i
  let k : R := ![t.val, t.val, w.val] i
  change k * originalLogResidueValues c (c * s ^ 2) 1 s (originalLogResidueIndex i j) = _
  rw [hf]
  fin_cases i
  · let z : R := u * (t⁻¹).val
    have h₁ : t.val * z = u := by dsimp [z]; rw [mul_left_comm, ht, mul_one]
    have h₂ : t.val * (z - 1) = u - t.val := by rw [mul_sub, h₁, mul_one]
    fin_cases j
    · change t.val * ((z - 1) * (t.val * z - 1)) = (u - t.val) * (u - 1)
      rw [← mul_assoc, h₂, h₁]
    · change t.val * ((t.val * z) * (z - 1)) = u * (u - t.val)
      rw [h₁, mul_left_comm, h₂]
    · change t.val * ((t.val * z - 1) * z) = u * (u - 1)
      rw [h₁, mul_left_comm, h₁, mul_comm]
  · let c := (t⁻¹).val
    have h₁ : t.val * (c * u) = u := by rw [← mul_assoc, ht, one_mul]
    have h₂ : t.val * (c * u - 1) = u - t.val := by rw [mul_sub, h₁, mul_one]
    fin_cases j
    · change t.val * ((u - 1) * (c * u - 1)) = (u - t.val) * (u - 1)
      rw [mul_left_comm, h₂, mul_comm]
    · change t.val * ((c * u - 1) * u) = u * (u - t.val)
      rw [← mul_assoc, h₂, mul_comm]
    · change t.val * ((c * u) * (u - 1)) = u * (u - 1)
      rw [← mul_assoc, h₁]
  · let z : R := (1 - u) * (w⁻¹).val
    have h₁ : w.val * z = 1 - u := by dsimp [z]; rw [mul_left_comm, hW, mul_one]
    have h₂ : w.val * (z - 1) = t.val - u := by
      rw [mul_sub, h₁, mul_one, hw]
      ring
    fin_cases j
    · change w.val * ((w.val * z) * (z - 1)) = (u - t.val) * (u - 1)
      rw [h₁, mul_left_comm, h₂]
      ring
    · change w.val * ((z - 1) * (w.val * z - 1)) = u * (u - t.val)
      rw [← mul_assoc, h₂, h₁]
      ring
    · change w.val * ((w.val * z - 1) * z) = u * (u - 1)
      rw [h₁, mul_left_comm, h₁]
      ring

/-- The common finite residue coordinates generate the unit ideal. -/
theorem commonFiniteLogResidue_span (t : Rˣ) (ht : IsUnit (t.val - 1)) (u : R) :
    Ideal.span (Set.range (commonFiniteLogResidueValues t.val u)) = ⊤ := by
  let I := Ideal.span (Set.range (commonFiniteLogResidueValues t.val u))
  have ha : (u - t.val) * (u - 1) ∈ I := Ideal.subset_span ⟨0, rfl⟩
  have hb : u * (u - t.val) ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hc : u * (u - 1) ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have hu : u ∈ I := by
    apply (Ideal.unit_mul_mem_iff_mem I ht).mp
    rw [show (t.val - 1) * u = u * (u - 1) - u * (u - t.val) by ring]
    exact I.sub_mem hc hb
  have hu' : u - 1 ∈ I := by
    apply (Ideal.unit_mul_mem_iff_mem I t.isUnit).mp
    rw [show t.val * (u - 1) = u * (u - 1) - (u - t.val) * (u - 1) by ring]
    exact I.sub_mem hc ha
  apply I.eq_top_iff_one.mpr
  simpa only [sub_sub_cancel] using I.sub_mem hu hu'

/-- There is no base point at infinity. -/
theorem commonInfinityLogResidue_span (t v : R) (ht : IsUnit (t - 1)) :
    Ideal.span (Set.range (commonInfinityLogResidueValues t v)) = ⊤ := by
  let I := Ideal.span (Set.range (commonInfinityLogResidueValues t v))
  have hb : 1 - t * v ∈ I := Ideal.subset_span ⟨1, rfl⟩
  have hc : 1 - v ∈ I := Ideal.subset_span ⟨2, rfl⟩
  have ht' : IsUnit (1 - t) := by simpa only [neg_sub] using ht.neg
  apply I.eq_top_of_isUnit_mem _ ht'
  rw [show 1 - t = (1 - t * v) - t * (1 - v) by ring]
  exact I.sub_mem hb (I.mul_mem_left t hc)

end WP.Geometry.GlobalConormal
