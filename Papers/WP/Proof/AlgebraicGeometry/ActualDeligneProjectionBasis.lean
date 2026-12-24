import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalPowerPresentations

/-! Choosing columns for a finite projective logarithmic power near a field-valued point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Matrix Module Submodule
variable {R T K : Type} [CommRing R] [CommRing T] [Field K] {r : ℕ}

/-- Columns adapted to a projector and its complement. -/
def splitColumn (E : Matrix (Fin r) (Fin r) R) (j : Bool × Fin r) : Fin r → R :=
  if j.1 then E.col j.2 else (1 - E).col j.2

theorem splitColumn_span (E : Matrix (Fin r) (Fin r) R) :
    Submodule.span R (Set.range (splitColumn E)) = ⊤ := by
  refine top_unique ?_
  rw [← (Pi.basisFun R (Fin r)).span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i,rfl⟩
  have h : (Pi.basisFun R (Fin r)) i =
      splitColumn E (true,i) + splitColumn E (false,i) := by
    simp only [splitColumn, ite_true, Bool.false_eq_true, ite_false, Pi.basisFun_apply]
    rw [← mulVec_single_one, ← mulVec_single_one, sub_mulVec, one_mulVec, add_sub_cancel]
  rw [h]
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self _))
    (Submodule.subset_span (Set.mem_range_self _))

def splitMatrix (E : Matrix (Fin r) (Fin r) R) (f : Fin r → Bool × Fin r) :
    Matrix (Fin r) (Fin r) R := Matrix.of fun i j => splitColumn E (f j) i

theorem splitMatrix_map (E : Matrix (Fin r) (Fin r) R) (f : Fin r → Bool × Fin r) (g : R →+* T) :
    (splitMatrix E f).map g = splitMatrix (E.map g) f := by
  ext i j
  simp only [splitMatrix, splitColumn, Matrix.map_apply, Matrix.of_apply]
  split
  · rfl
  · simp [Matrix.col, Matrix.one_apply]

theorem splitMatrix_det (E : Matrix (Fin r) (Fin r) R) (g : R →+* K) :
    ∃ f, g (splitMatrix E f).det ≠ 0 := by
  classical
  let v := splitColumn (E.map g)
  obtain ⟨s,hs,he,hl⟩ := exists_linearIndependent K (Set.range v)
  have hf : s.Finite := (Set.finite_range v).subset hs
  let _ := hf.fintype
  have hp : ⊤ ≤ Submodule.span K (Set.range ((↑) : s → Fin r → K)) := by
    rw [Subtype.range_coe, he, splitColumn_span]
  let b := Module.Basis.mk hl hp
  have hcard : Fintype.card (Fin r) = Fintype.card s :=
    ((Module.finrank_eq_card_basis (Pi.basisFun K (Fin r))).symm).trans
      (Module.finrank_eq_card_basis b)
  let e := Fintype.equivOfCardEq hcard
  choose f h using fun j => hs (e j).property
  refine ⟨f,?_⟩
  rw [RingHom.map_det]
  change ((splitMatrix E f).map g).det ≠ 0
  rw [splitMatrix_map]
  apply IsUnit.ne_zero
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_cols_iff_isUnit]
  have hm : (splitMatrix (E.map g) f).col = ((↑) : s → Fin r → K) ∘ e := funext h
  rw [hm]
  exact hl.comp e e.injective

end WP.AlgebraicGeometry.MarkedCurves.Deligne
