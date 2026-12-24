import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeRealTop
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating

/-! The real top form of an elementary trace term is obtained by multiplying
nine complex-valued real two-forms. The reordering sign is positive in degree nine. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

open ExteriorAlgebra

abbrev ComplexForms (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  ExteriorAlgebra ℂ (V →L[ℝ] ℂ)

section Reading

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

private def rowValues (x : Fin n → V) : (V →L[ℝ] ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun u i := u (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def determinant (x : Fin n → V) : (V →L[ℝ] ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ :=
  Matrix.detRowAlternating.compLinearMap (rowValues x)

/-- Evaluate the homogeneous component of degree n on n real vectors. -/
def readExterior (x : Fin n → V) : ComplexForms V →ₗ[ℂ] ℂ :=
  liftAlternating fun m => if h : m = n then h.symm ▸ determinant x else 0

theorem readExterior_simple (x : Fin n → V) (u : Fin n → V →L[ℝ] ℂ) :
    readExterior x (ιMulti ℂ n u) = (Matrix.of fun i j => u i (x j)).det := by
  rw [readExterior, liftAlternating_apply_ιMulti, dite_eq_left rfl]
  rfl

theorem readExterior_other (x : Fin n → V) {m : ℕ} (u : Fin m → V →L[ℝ] ℂ) (h : m ≠ n) :
    readExterior x (ιMulti ℂ m u) = 0 := by
  rw [readExterior, liftAlternating_apply_ιMulti, dite_eq_right h]
  rfl

end Reading

/-- Moving every second factor past all later first factors takes n choose 2 swaps. -/
theorem reorder_pairs {M : Type} [AddCommGroup M] [Module ℂ M] {n : ℕ} (u v : Fin n → M) :
    (List.ofFn fun i => ι ℂ (u i) * ι ℂ (v i)).prod =
      ((-1 : ℤˣ) ^ n.choose 2) • (ιMulti ℂ n u * ιMulti ℂ n v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    change ι ℂ (u 0) * ι ℂ (v 0) *
      (List.ofFn fun i => ι ℂ (Matrix.vecTail u i) * ι ℂ (Matrix.vecTail v i)).prod = _
    rw [ih, mul_smul_comm, mul_assoc, ← mul_assoc (ι ℂ (v 0)),
      ι_mul_ιMulti_anticomm, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
      Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.add_comm n (n.choose 2),
      ιMulti_succ_apply, ιMulti_succ_apply]
    simp only [mul_assoc]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A weight differential followed by a holomorphic matrix-entry differential. -/
def pairForm (w : V →L[ℝ] ℝ) (a : V →L[ℂ] ℂ) : ComplexForms V :=
  ι ℂ (Complex.ofRealCLM.comp w) * ι ℂ (a.restrictScalars ℝ)

/-- Regard a holomorphic cotangent vector as a complex-valued real covector. -/
def holCovector : (V →L[ℂ] ℂ) →ₗ[ℂ] (V →L[ℝ] ℂ) where
  toFun a := a.restrictScalars ℝ
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

def holMap : Forms V →ₐ[ℂ] ComplexForms V := ExteriorAlgebra.map holCovector

theorem holMap_ι (a : V →L[ℂ] ℂ) :
    holMap (ι ℂ a) = ι ℂ (a.restrictScalars ℝ) := by
  rw [holMap, ExteriorAlgebra.map_apply_ι]
  rfl

variable (w : Fin 9 → V →L[ℝ] ℝ) (a : Fin 9 → V →L[ℂ] ℂ)

/-- Integration can read the product before expanding the holomorphic trace. -/
theorem read_split (T : ⋀[ℂ]^9 (V →L[ℂ] ℂ)) (x : Fin 18 → V) :
    readExterior x ((List.ofFn fun i => ι ℂ (Complex.ofRealCLM.comp (w i))).prod *
      holMap T.val) = complexTop w T x := by
  have h : T ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ 9)) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,rfl⟩ := h
    change readExterior x (ιMulti ℂ 9 (fun i => Complex.ofRealCLM.comp (w i)) *
      holMap (ιMulti ℂ 9 a)) = _
    rw [holMap, ExteriorAlgebra.map_apply_ιMulti, ιMulti_mul_ιMulti,
      readExterior_simple, complexTop_simple]
    rfl
  | zero =>
    rw [Submodule.coe_zero, map_zero, mul_zero, map_zero, map_zero]
    rfl
  | add _ _ _ _ h₁ h₂ =>
    rw [Submodule.coe_add, map_add, mul_add, map_add, map_add,
      ContinuousAlternatingMap.add_apply, h₁, h₂]
  | smul _ _ _ h =>
    rw [Submodule.coe_smul, map_smul, mul_smul_comm, map_smul, map_smul,
      ContinuousAlternatingMap.smul_apply, h]

theorem pairProduct_nine :
    (List.ofFn fun i : Fin 9 => pairForm (w i) (a i)).prod = ιMulti ℂ 18 (stack w a) := by
  have hs : (-1 : ℤˣ) ^ Nat.choose 9 2 = 1 := by decide
  unfold pairForm
  rw [reorder_pairs (fun i => Complex.ofRealCLM.comp (w i))
    (fun i => (a i).restrictScalars ℝ), hs, one_smul, ιMulti_mul_ιMulti]
  rfl

theorem read_pairProduct (x : Fin 18 → V) :
    readExterior x (List.ofFn fun i : Fin 9 => pairForm (w i) (a i)).prod =
      complexTop w (exteriorPower.ιMulti ℂ 9 a) x := by
  rw [pairProduct_nine, readExterior_simple, complexTop_simple]

theorem realTop_pairProduct (c : ℂ) (x : Fin 18 → V) :
    realTop c w (exteriorPower.ιMulti ℂ 9 a) x =
      (c * readExterior x (List.ofFn fun i : Fin 9 => pairForm (w i) (a i)).prod).re := by
  rw [read_pairProduct, realTop_apply]

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
