import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Group

/-! The adjoint tests of the original ordered handle holonomy
relation identify precisely the simultaneous stabilizer of its
actual marked generators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.GenuineChildCut

variable {G V : Type*} [Group G] [MulAction G V]

/-- The group word for one marked handle. -/
def actualMarkedHandleWord (a b : G) : G := a * b * a⁻¹ * b⁻¹

/-- The two adjoint tests in the differential of the actual
commutator word force invariance under both original generators. -/
theorem actualMarkedHandleWord_fixed_of_adjoint_tests (a b : G) (u : V)
    (hA : (a * b * a⁻¹) • u = u)
    (hB : a⁻¹ • u = (actualMarkedHandleWord a b)⁻¹ • u) :
    a • u = u ∧ b • u = u := by
  have hWord : (actualMarkedHandleWord a b * a⁻¹) • u = u := by
    rw [mul_smul, hB, smul_inv_smul]
  have hFactor : actualMarkedHandleWord a b * a⁻¹ =
      (a * b * a⁻¹) * (a * b)⁻¹ := by
    unfold actualMarkedHandleWord
    group
  rw [hFactor, mul_smul] at hWord
  have hPA : (a * b * a⁻¹)⁻¹ • u = u := (inv_smul_eq_iff).2 hA.symm
  have hInv : (a * b)⁻¹ • u = u := by
    calc
      (a * b)⁻¹ • u =
          (a * b * a⁻¹)⁻¹ • ((a * b * a⁻¹) • ((a * b)⁻¹ • u)) :=
        (inv_smul_smul _ _).symm
      _ = u := by rw [hWord, hPA]
  have hAB : (a * b) • u = u := ((inv_smul_eq_iff).mp hInv).symm
  have hAI : a⁻¹ • u = u := by
    rw [show a⁻¹ = (a * b)⁻¹ * (a * b * a⁻¹) by group, mul_smul, hA, hInv]
  have ha : a • u = u := ((inv_smul_eq_iff).mp hAI).symm
  have hb : b • u = u := by
    rw [show b = a⁻¹ * (a * b) by group, mul_smul, hAB, hAI]
  exact ⟨ha, hb⟩

/-- Prefix product for the original ordered handle holonomy relation. -/
def actualMarkedHandlePrefix {n : ℕ} (A B : Fin n → G) (i : Fin (n + 1)) : G :=
  ((List.ofFn fun j => actualMarkedHandleWord (A j) (B j)).take i.val).prod

theorem actualMarkedHandlePrefix_zero {n : ℕ} (A B : Fin n → G) :
    actualMarkedHandlePrefix A B 0 = 1 := by simp [actualMarkedHandlePrefix]

theorem actualMarkedHandlePrefix_succ {n : ℕ} (A B : Fin n → G) (i : Fin n) :
    actualMarkedHandlePrefix A B i.succ =
      actualMarkedHandlePrefix A B i.castSucc * actualMarkedHandleWord (A i) (B i) := by
  have h : i.val < (List.ofFn fun j => actualMarkedHandleWord (A j) (B j)).length := by
    simpa only [List.length_ofFn] using i.isLt
  unfold actualMarkedHandlePrefix
  change ((List.ofFn fun j => actualMarkedHandleWord (A j) (B j)).take (i.val + 1)).prod = _
  rw [List.prod_take_succ _ i.val h]
  simp only [Fin.val_castSucc, List.getElem_ofFn]

private theorem actualMarkedHandleWord_smul_fixed {a b : G} {u : V}
    (ha : a • u = u) (hb : b • u = u) : actualMarkedHandleWord a b • u = u := by
  have hai : a⁻¹ • u = u := (inv_smul_eq_iff).2 ha.symm
  have hbi : b⁻¹ • u = u := (inv_smul_eq_iff).2 hb.symm
  simp only [actualMarkedHandleWord, mul_smul, hbi, hai, hb, ha]

/-- The actual prefix-transported adjoint annihilator tests
give the simultaneous invariance of the original generators. -/
theorem actualMarkedHandlePrefix_fixed_of_adjoint_tests {n : ℕ} (A B : Fin n → G) (u : V)
    (hA : ∀ i, (A i * B i * (A i)⁻¹) • ((actualMarkedHandlePrefix A B i.castSucc)⁻¹ • u) =
      (actualMarkedHandlePrefix A B i.castSucc)⁻¹ • u)
    (hB : ∀ i, (A i)⁻¹ • ((actualMarkedHandlePrefix A B i.castSucc)⁻¹ • u) =
      (actualMarkedHandleWord (A i) (B i))⁻¹ •
        ((actualMarkedHandlePrefix A B i.castSucc)⁻¹ • u)) :
    ∀ i, A i • u = u ∧ B i • u = u := by
  have hPre : ∀ i, (actualMarkedHandlePrefix A B i)⁻¹ • u = u := by
    intro i
    induction i using Fin.induction with
    | zero => rw [actualMarkedHandlePrefix_zero, inv_one, one_smul]
    | succ j hi =>
      have h := actualMarkedHandleWord_fixed_of_adjoint_tests (A j) (B j)
        ((actualMarkedHandlePrefix A B j.castSucc)⁻¹ • u) (hA j) (hB j)
      rw [hi] at h
      rw [actualMarkedHandlePrefix_succ, mul_inv_rev, mul_smul, hi]
      exact (inv_smul_eq_iff).2 (actualMarkedHandleWord_smul_fixed h.1 h.2).symm
  intro i
  have h := actualMarkedHandleWord_fixed_of_adjoint_tests (A i) (B i)
    ((actualMarkedHandlePrefix A B i.castSucc)⁻¹ • u) (hA i) (hB i)
  simpa only [hPre] using h

end WP.V5.GenuineChildCut
