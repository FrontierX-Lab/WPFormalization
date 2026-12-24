import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAuxiliarySymbol

/-! Determinants of arbitrary complements in the graded ring of a stable
curve. The columns may specialize to dependent sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

def volume (B : SectionBasis F m s) (v : Fin r → ringOf F) : R := by
  classical
  exact if h : r = s then
    if j : ∃ M : Matrix (Fin r) (Fin r) R,
        Records v (h.symm ▸ B : SectionBasis F m r).val (RingHom.id _) M then
      j.choose.det
    else 0
  else 0

theorem volume_eq (B : SectionBasis F m r) (v : Fin r → ringOf F)
    {M : Matrix (Fin r) (Fin r) R} (h : Records v B.val (RingHom.id _) M) :
    volume B v = M.det := by
  have hh : ∃ N : Matrix (Fin r) (Fin r) R, Records v B.val (RingHom.id _) N := ⟨M,h⟩
  simp only [volume, dite_true, dite_eq_left hh]
  rw [hh.choose_spec.unique h B.independent]

theorem volume_change [Nontrivial R] (B : SectionBasis F m s) (A : SectionBasis F m r)
    {v : Fin r → ringOf F} (hv : ∀ j, v j ∈ actualStablePowerPiece F m) :
    volume B v = A.factor B (Iso.refl F) * volume A v := by
  obtain rfl := A.length_eq B (Iso.refl F)
  have e (i) : RingHom.id (ringOf F) (v i) ∈ Submodule.span R (Set.range A.val) := by
    rw [A.span]
    exact hv i
  obtain ⟨M,hM⟩ := exists_records e
  have h := A.records B (Iso.refl F)
  rw [forward_id] at h
  rw [volume_eq B v (hM.comp h (fun _ => rfl)), volume_eq A v hM,
    Matrix.det_mul, SectionBasis.factor_same]

variable {C : Cut F a k} {x : SectionBasis F d r}

def augmented (c : ringOf F) (x : SectionBasis F d r) (v : Fin k → ringOf F) :
    Fin (r + k) → ringOf F :=
  Fin.addCases (fun i => c * x.val i) v

def values (C : Cut F a k) (v : Fin k → ringOf F) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => C.eval i (v j)

theorem volume_first (p : Columns C x m) (v : Fin k → ringOf F)
    (hv : ∀ i, v i ∈ actualStablePowerPiece F m) :
    volume p.frame (augmented C.eqn x v) = (values C v).det := by
  have hm (i) : RingHom.id (ringOf F) (augmented C.eqn x v i) ∈
      Submodule.span R (Set.range p.frame.val) := by
    rw [p.frame.span, RingHom.id_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [augmented, Fin.addCases_left, ← p.first]
      exact p.frame.mem _
    · rw [augmented, Fin.addCases_right]
      exact hv j
  obtain ⟨M,hM⟩ := exists_records hm
  let L (i : Fin k) := (C.eval i).toLinearMap
  have hz (i : Fin k) (j : Fin r) : L i (p.frame.val (Fin.castAdd k j)) = 0 := by
    change C.eval i _ = _
    rw [p.first, map_mul, C.vanishes, zero_mul]
  have h (j : Fin r) : ∀ i, M i (Fin.castAdd k j) = if i = Fin.castAdd k j then 1 else 0 := by
    apply Fintype.linearIndependent_iffₛ.mp p.frame.independent
    rw [← hM, RingHom.id_apply, augmented, Fin.addCases_left, ← p.first]
    simp [ite_smul]
  let e : Fin (r + k) ≃ Fin r ⊕ Fin k := finSumFinEquiv.symm
  have hi : Function.Injective (Fin.castAdd k : Fin r → Fin (r + k)) :=
    Fin.castAdd_injective _ _
  have hB : Matrix.reindex e e M = Matrix.fromBlocks 1
      (M.submatrix (Fin.castAdd k) (Fin.natAdd r)) 0 (values C v) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change M (Fin.castAdd k i) (Fin.castAdd k j) = (1 : Matrix (Fin r) (Fin r) R) i j
        simp only [h, Matrix.one_apply, hi.eq_iff]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change M (Fin.natAdd r i) (Fin.castAdd k j) = 0
        rw [h, ite_eq_right]
        intro he
        have := congrArg Fin.val he
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      | inr j =>
        change M (Fin.natAdd r i) (Fin.natAdd r j) = C.eval i (v j)
        rw [← residue_column p.frame.val L hz p.last (fun l => M l (Fin.natAdd r j)) i,
          ← hM, RingHom.id_apply, augmented, Fin.addCases_right]
        rfl
  rw [volume_eq _ _ hM, ← Matrix.det_reindex_self e M, hB, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul]

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
