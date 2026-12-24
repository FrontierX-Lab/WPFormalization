import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetExtension

/-! The successive jets form an actual free basis over an arbitrary affine ground ring. -/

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

variable (h : RingHom.ker ε.toRingHom = Ideal.span {t})

include h in
theorem expand (d : ℕ) (x : A) :
    ∃ (c : Fin d → R) (a : A), x = poly t c + t ^ d * a := by
  induction d generalizing x with
  | zero => exact ⟨fun _ => 0, x, by simp [poly]⟩
  | succ d ih =>
    have hx : x - algebraMap R A (ε x) ∈ Ideal.span {t} := by
      rw [← h, RingHom.mem_ker]
      change ε (x - algebraMap R A (ε x)) = 0
      rw [map_sub, ε.commutes]
      exact sub_self _
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx
    obtain ⟨c, b, hb⟩ := ih a
    refine ⟨Fin.cons (ε x) c, b, ?_⟩
    rw [poly_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    conv_lhs => rw [sub_eq_iff_eq_add.mp ha, hb]
    rw [pow_succ]
    ring

def jetBasisVector (d : ℕ) (i : Fin d) : Q t d :=
  Ideal.Quotient.mk _ (t ^ i.val)

theorem jetBasis_sum (c : Fin d → R) :
    ∑ i, c i • jetBasisVector t d i = mk (R := R) t d (poly t c) := by
  rw [poly, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Algebra.smul_def, map_smul]
  rfl

include h in
theorem jetBasis_span (d : ℕ) :
    Submodule.span R (Set.range (jetBasisVector t d)) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c,b,hb⟩ := expand t ε h d a
  apply (Submodule.mem_span_range_iff_exists_fun R).mpr
  refine ⟨c, ?_⟩
  rw [jetBasis_sum, hb]
  symm
  apply Ideal.Quotient.eq.mpr
  rw [add_sub_cancel_left, Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

include h in
theorem jetBasis_independent (ht : IsLeftRegular t) (d : ℕ) :
    LinearIndependent R (jetBasisVector t d) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  rw [jetBasis_sum] at hc
  have hz : t ^ d ∣ poly t c := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hc)
  have hε : ε t = 0 := by
    change t ∈ RingHom.ker ε.toRingHom
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact (leading t ε ht hε j c 0 (by simpa using hz)).2.trans (map_zero ε)

def jetBasis (ht : IsLeftRegular t) (h : RingHom.ker ε.toRingHom = Ideal.span {t}) (d : ℕ) :
    Module.Basis (Fin d) R (Q t d) :=
  Module.Basis.mk (jetBasis_independent t ε h ht d) (jetBasis_span t ε h d).ge

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
