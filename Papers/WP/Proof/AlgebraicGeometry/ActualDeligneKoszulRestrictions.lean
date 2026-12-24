import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitPowerDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneKoszulPermutation

/-! Mixed sections in the common power and their determinants by restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

/-- Product of the values of a homogeneous equation along a split divisor. -/
def along {a b : ℕ} (C : Cut F a k) (D : Cut F b l) : R :=
  ∏ i, D.eval i C.eqn

variable {a b m' t : ℕ} {C : Cut F a k} {D : Cut F b l} {x : SectionBasis F d r}
    (p : Columns C x m) (q : Columns D x m')

/-- The common section list begins with the product times the original sections.
The other two blocks lift point values on each divisor. -/
def mixed : Fin (r + k + l) → ringOf F :=
  Fin.addCases (fun j => D.eqn * p.frame.val j)
    (fun j => C.eqn * q.frame.val (Fin.natAdd r j))

theorem rotate_mixed : mixed p q = mixed q p ∘ rotate r k l := by
  apply rotate_columns
  · intro i
    simp only [mixed, Fin.addCases_left, p.first, q.first]
    ac_rfl
  · intro i
    simp [mixed]
  · intro i
    simp [mixed]

theorem mixed_mem (h : b + m = t) (h' : a + m' = t) :
    ∀ i, mixed p q i ∈ actualStablePowerPiece F t := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · rw [mixed, Fin.addCases_left, ← h]
    exact SetLike.mul_mem_graded (A := actualStablePowerPiece F) D.grade (p.frame.mem i)
  · rw [mixed, Fin.addCases_right, ← h']
    exact SetLike.mul_mem_graded (A := actualStablePowerPiece F) C.grade (q.frame.mem _)

theorem mixed_det (h : b + m = t) (h' : a + m' = t)
    (y : SectionBasis F m (r + k)) (w : Columns D y t) :
    ∃ M : Matrix (Fin (r + k + l)) (Fin (r + k + l)) R,
      Records (mixed p q) w.frame.val (RingHom.id _) M ∧
      M.det = p.frame.factor y (Iso.refl F) * along C D := by
  have hm (i) : RingHom.id (ringOf F) (mixed p q i) ∈
      Submodule.span R (Set.range w.frame.val) := by
    rw [w.frame.span]
    exact mixed_mem p q h h' i
  obtain ⟨M, hM⟩ := exists_records hm
  refine ⟨M, hM, ?_⟩
  let L (i : Fin l) := (D.eval i).toLinearMap
  have hz (i : Fin l) (j : Fin (r + k)) : L i (w.frame.val (Fin.castAdd l j)) = 0 := by
    change D.eval i _ = _
    rw [w.first, map_mul, D.vanishes, zero_mul]
  have hb (j : Fin (r + k)) : ∑ i, M i (Fin.castAdd l j) • w.frame.val i =
      ∑ i, ((1 : R) * p.frame.matrix y (Iso.refl F) i j) • w.frame.val (Fin.castAdd l i) := by
    have he := p.frame.records y (Iso.refl F) j
    rw [forward_id, RingHom.id_apply] at he
    rw [← hM _, RingHom.id_apply, mixed, Fin.addCases_left, he, Finset.mul_sum]
    simp only [one_mul, w.first, mul_smul_comm]
  have hd (i j : Fin l) : L i (∑ u, M u (Fin.natAdd (r + k) j) • w.frame.val u) =
      if i = j then D.eval i C.eqn ^ 1 else 0 := by
    rw [← hM _, RingHom.id_apply, mixed, Fin.addCases_right]
    change D.eval i _ = _
    rw [map_mul, q.last]
    simp [mul_ite]
  rw [residue_det w.frame.val w.frame.independent L hz w.last M
    (p.frame.matrix y (Iso.refl F)) 1 (fun i => D.eval i C.eqn) 1 hb hd, one_pow,
    one_mul, pow_one, ← p.frame.factor_same, along]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
