import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeMaurer
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePairProduct

/-! Reorder the weight differentials in an ordered matrix product, then read
the resulting trace on real tangent vectors. -/

noncomputable section
set_option autoImplicit false

open Matrix ExteriorAlgebra

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character

abbrev RealMat (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Matrix (Fin 4) (Fin 4) (ComplexForms V)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def slot (w : V →L[ℝ] ℝ) (M : Mat V) : RealMat V :=
  Matrix.of fun i j => ι ℂ (Complex.ofRealCLM.comp w) * holMap (M i j)

private theorem reorder_entry {n : ℕ} (b : V →L[ℝ] ℂ) (u : Fin n → V →L[ℝ] ℂ)
    (A B : Forms V) (h : A ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ)) :
    ι ℂ b * holMap A * (((-1 : ℤˣ) ^ n.choose 2) • (ιMulti ℂ n u * holMap B)) =
      ((-1 : ℤˣ) ^ n.succ.choose 2) • (ι ℂ b * ιMulti ℂ n u * holMap (A * B)) := by
  rw [exteriorPower, pow_one] at h
  obtain ⟨a,rfl⟩ := h
  rw [map_mul, holMap_ι, mul_smul_comm, mul_assoc, ← mul_assoc (ι ℂ (a.restrictScalars ℝ)),
    ι_mul_ιMulti_anticomm, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
    Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.add_comm n (n.choose 2)]
  simp only [mul_assoc]

theorem prod_slots {n : ℕ} (w : Fin n → V →L[ℝ] ℝ) (M : Fin n → Mat V)
    (h : ∀ k i j, M k i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ)) (i j : Fin 4) :
    (List.ofFn fun k => slot (w k) (M k)).prod i j =
      ((-1 : ℤˣ) ^ n.choose 2) •
        (ιMulti ℂ n (fun k => Complex.ofRealCLM.comp (w k)) *
          holMap ((List.ofFn M).prod i j)) := by
  induction n generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ιMulti_succ_apply, map_sum, Finset.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [ih (fun k => w k.succ) (fun k => M k.succ) (fun k => h k.succ)]
    exact reorder_entry _ _ _ _ (h 0 i r)

variable (w : Fin 9 → V →L[ℝ] ℝ) (M : Fin 9 → Mat V)
    (h : ∀ k i j, M k i j ∈ ⋀[ℂ]^1 (V →L[ℂ] ℂ))

private theorem ofFn_prod9 : (List.ofFn M).prod = prod9 M := by
  simp only [List.ofFn_succ, List.prod_cons, List.ofFn_zero, List.prod_nil, mul_one]
  rfl

include h

theorem trace_slots :
    (List.ofFn fun i => slot (w i) (M i)).prod.trace =
      (List.ofFn fun i => ι ℂ (Complex.ofRealCLM.comp (w i))).prod * holMap (prod9 M).trace := by
  have hs : (-1 : ℤˣ) ^ Nat.choose 9 2 = 1 := by decide
  simp only [Matrix.trace, Matrix.diag_apply, prod_slots w M h, hs, one_smul, ofFn_prod9,
    map_sum, Finset.mul_sum, ιMulti_apply]

theorem read_exterior_slots (x : Fin 18 → V) :
    readExterior x ((List.ofFn fun i => slot (w i) (M i)).prod.trace) =
      complexTop w ⟨(prod9 M).trace, trace_prod9_degree M h⟩ x := by
  rw [trace_slots w M h]
  exact read_split w ⟨(prod9 M).trace, trace_prod9_degree M h⟩ x

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character
