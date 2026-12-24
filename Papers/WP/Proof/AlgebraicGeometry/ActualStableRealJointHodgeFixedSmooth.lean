import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeFixedCup
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeSmoothTop

/-! The exterior trace of fixed holomorphic transition functions gives a
smooth real top form after inserting smooth weight differentials. -/

noncomputable section
set_option autoImplicit false
open Matrix
open scoped ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {x : V}

private theorem det_smooth (A : V → Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ i j, ContDiffAt ℝ ∞ (fun y => A y i j) x) :
    ContDiffAt ℝ ∞ (fun y => (A y).det) x := by
  simp only [Matrix.det_apply]
  apply ContDiffAt.sum
  intro σ _
  have p : ContDiffAt ℝ ∞ (fun y => ∏ i, A y (σ i) i) x :=
    contDiffAt_prod fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · simpa only [hs, one_smul] using p
  simpa [hs] using p.neg

private theorem back_smooth (f : V → Group4)
    (h : ∀ i j, AnalyticAt ℂ (fun y => (f y).val i j) x) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun y => (f y).inv i j) x := by
  let A := fun y => (f y).val
  have ha (r s) : ContDiffAt ℝ ∞ (fun y => A y r s) x :=
    (h r s).contDiffAt.restrict_scalars ℝ
  have hd : (A x).det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero (f x)
  have hb : ContDiffAt ℝ ∞
      (fun y => ((A y).updateRow j (Pi.single i 1)).det) x := by
    apply det_smooth
    intro r s
    simp only [Matrix.updateRow_apply]
    by_cases he : r = j
    · simp only [he, ↓reduceIte]
      exact contDiffAt_const
    simp only [ite_eq_right he]
    exact ha r s
  simp only [Units.inv_eq_val_inv, Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def,
    Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
  exact ((det_smooth A ha).fun_inv hd).mul hb

/-- A finite sum of fixed exterior coefficients times smooth scalars. -/
private inductive Expansion (x : V) : (V → Forms V) → Prop where
  | scalar (b : Forms V) {u : V → ℂ} (h : ContDiffAt ℝ ∞ u x) :
      Expansion x (fun y => u y • b)
  | add {u v : V → Forms V} (hu : Expansion x u) (hv : Expansion x v) :
      Expansion x (fun y => u y + v y)

namespace Expansion

variable {u v : V → Forms V}

private theorem const (b : Forms V) : Expansion x (fun _ => b) := by
  simpa only [one_smul] using
    (Expansion.scalar b (contDiffAt_const (c := (1 : ℂ)) (x := x)))

private theorem sum {I : Type} (s : Finset I) (f : I → V → Forms V)
    (h : ∀ i, Expansion x (f i)) : Expansion x (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (x := x) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private theorem mul (hu : Expansion x u) (hv : Expansion x v) :
    Expansion x (fun y => u y * v y) := by
  induction hu with
  | add _ _ ih ij => simp only [add_mul]; exact ih.add ij
  | @scalar a g hg =>
    induction hv with
    | add _ _ ih ij => simp only [mul_add]; exact ih.add ij
    | @scalar b f hf =>
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      exact Expansion.scalar (a * b) (hf.mul hg)

private theorem read (hu : Expansion x u) (φ : Forms V →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun y => φ (u y)) x := by
  induction hu with
  | scalar b h =>
    simp only [map_smul, smul_eq_mul]
    exact h.mul contDiffAt_const
  | add _ _ ih ij => simp only [map_add]; exact ih.add ij

variable [FiniteDimensional ℂ V]

private theorem differential {u : V → ℂ} (h : AnalyticAt ℂ u x) :
    Expansion x (fun y => ExteriorAlgebra.ι ℂ (fderiv ℂ u y)) := by
  let b := Module.finBasis ℂ (V →L[ℂ] ℂ)
  have hs (y : V) : ExteriorAlgebra.ι ℂ (fderiv ℂ u y) =
      ∑ j, b.coord j (fderiv ℂ u y) • ExteriorAlgebra.ι ℂ (b j) := by
    conv_lhs => rw [← b.sum_repr (fderiv ℂ u y)]
    simp only [map_sum, map_smul, Module.Basis.coord_apply]
  simp_rw [hs]
  apply Expansion.sum
  intro j
  apply Expansion.scalar
  exact ((LinearMap.toContinuousLinearMap (b.coord j)).contDiff.contDiffAt.comp x
    h.fderiv.contDiffAt).restrict_scalars ℝ

omit [FiniteDimensional ℂ V] in
private theorem matrix_mul {A B : V → Mat V} (ha : ∀ i j, Expansion x (fun y => A y i j))
    (hb : ∀ i j, Expansion x (fun y => B y i j)) (i j : Fin 4) :
    Expansion x (fun y => (A y * B y) i j) := by
  simp only [Matrix.mul_apply]
  apply Expansion.sum
  intro k
  exact (ha i k).mul (hb k j)

private theorem matrices (l : List (V → Group4))
    (h : ∀ f ∈ l, ∀ i j, AnalyticAt ℂ (fun y => (f y).val i j) x) (i j : Fin 4) :
    Expansion x (fun y => fixedWedge l y i j) ∧ Expansion x (fun y => fixedUndo l y i j) := by
  induction l generalizing i j with
  | nil => exact ⟨const _, const _⟩
  | cons f l ih =>
    have hf := h f List.mem_cons_self
    have ht := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    constructor
    · exact matrix_mul (A := fixedDiff f) (B := fixedWedge l)
        (fun r s => differential (hf r s)) (fun r s => (ht r s).1) i j
    refine matrix_mul (A := fixedUndo l) (B := fixedBack f) (fun r s => (ht r s).2)
      (fun r s => ?_) i j
    change Expansion x (fun y => algebraMap ℂ (Forms V) ((f y).inv r s))
    simpa only [Algebra.smul_def, mul_one] using
      (Expansion.scalar (1 : Forms V) (back_smooth f hf r s))

end Expansion

variable [FiniteDimensional ℂ V]

theorem fixedCup_smooth (l : List (V → Group4))
    (h : ∀ f ∈ l, ∀ i j, AnalyticAt ℂ (fun y => (f y).val i j) x)
    (φ : Forms V →ₗ[ℂ] ℂ) : ContDiffAt ℝ ∞ (fun y => φ (fixedCup l y)) x := by
  apply Expansion.read
  change Expansion x (fun y => fixedCup l y)
  simp only [fixedCup, Matrix.trace, Matrix.diag_apply]
  apply Expansion.sum
  intro i
  exact Expansion.matrix_mul (A := fixedWedge l) (B := fixedUndo l)
    (fun r s => (Expansion.matrices l h r s).1)
    (fun r s => (Expansion.matrices l h r s).2) i i

theorem fixed_smooth (c : ℂ) (w : V → Fin 9 → V →L[ℝ] ℝ)
    (hw : ∀ i, ContDiffAt ℝ ∞ (fun y => w y i) x)
    (l : List (V → Group4)) (hl : l.length = 9)
    (h : ∀ f ∈ l, ∀ i j, AnalyticAt ℂ (fun y => (f y).val i j) x) :
    ContDiffAt ℝ ∞ (fun y => realTop c (w y) (fixedNinth l hl y)) x :=
  realTop_smooth c w hw (fixedNinth l hl) (fixedCup_smooth l h)

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
