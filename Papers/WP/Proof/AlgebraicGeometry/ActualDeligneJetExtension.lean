import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetDeterminant

/-! Matrices of adapted sections and their actual truncated Cartier expansions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open scoped BigOperators
open Matrix

namespace Jets

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {d : ℕ} (t : A) (ε : A →ₐ[R] R)

variable {r : ℕ} {V : Type} [AddCommGroup V] [Module R V]

abbrev Q (d : ℕ) := A ⧸ Ideal.span ({t ^ d} : Set A)

def mk (d : ℕ) : A →ₐ[R] Q t d := Ideal.Quotient.mkₐ R _

variable (y : Fin (r + d) → V) (M : Matrix (Fin (r + d)) (Fin (r + d)) R)

private theorem old_column (hy : LinearIndependent R y)
    (j : Fin r) (c : Fin r → R)
    (h : ∑ i, M i (Fin.castAdd d j) • y i = ∑ i, c i • y (Fin.castAdd d i)) :
    (∀ i, M (Fin.castAdd d i) (Fin.castAdd d j) = c i) ∧
      ∀ i : Fin d, M (Fin.natAdd r i) (Fin.castAdd d j) = 0 := by
  let z (i : Fin (r + d)) : R := Fin.addCases c (fun _ : Fin d => (0 : R)) i
  have he : ∑ i, M i (Fin.castAdd d j) • y i = ∑ i, z i • y i := by
    rw [h, Fin.sum_univ_add]
    simp [z]
  have hh := Fintype.linearIndependent_iffₛ.mp hy (fun i => M i (Fin.castAdd d j)) z he
  exact ⟨fun i => by simpa [z] using hh (Fin.castAdd d i),
    fun i => by simpa [z] using hh (Fin.natAdd r i)⟩

theorem adapted (ht : IsLeftRegular t) (hε : ε t = 0)
    (hy : LinearIndependent R y) (B : Matrix (Fin r) (Fin r) R)
    (L : V →ₗ[R] Q t d) (u w : A)
    (hb : ∀ j : Fin r,
      ∑ i, M i (Fin.castAdd d j) • y i = ∑ i, B i j • y (Fin.castAdd d i))
    (hz : ∀ i : Fin r, L (y (Fin.castAdd d i)) = 0)
    (hk : ∀ i : Fin d, L (y (Fin.natAdd r i)) = mk (R := R) t d (t ^ i.val))
    (hf : ∀ j : Fin d, L (∑ i, M i (Fin.natAdd r j) • y i) =
      mk (R := R) t d (w * (t * u) ^ j.val)) :
    M.det = B.det * (ε w ^ d * ε u ^ order d) := by
  have hh (j : Fin r) := old_column y M hy j (fun i => B i j) (hb j)
  refine extension t ε ht hε B M u w (fun i j => (hh j).1 i) (fun i j => (hh j).2 i) ?_
  intro j
  let v (i : Fin d) := M (Fin.natAdd r i) (Fin.natAdd r j)
  have he : w * (t * u) ^ j.val = t ^ j.val * (w * u ^ j.val) := by rw [mul_pow]; ring
  have hj := hf j
  rw [he, Fin.sum_univ_add, map_add, map_sum, map_sum] at hj
  simp only [map_smul, hz, hk, smul_zero, Finset.sum_const_zero, zero_add] at hj
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  change mk (R := R) t d (poly t v) = _
  rw [poly, map_sum]
  refine Eq.trans ?_ hj
  apply Finset.sum_congr rfl
  intro i _
  rw [← Algebra.smul_def, map_smul]

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
