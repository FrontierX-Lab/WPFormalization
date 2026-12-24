import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealGeometricPsiSymmetry

/-! Evaluation on all degree lists of the stable four-point sphere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale
variable {g n : ℕ} (hr : 2 < 2 * g + n)


theorem geometricPsi_four : geometricPsi 0 [1, 0, 0, 0] = 1 := by
  rw [geometricPsi_eq _ _ (by decide) (by simp)]
  have h : (fun i : Fin 4 => (([1, 0, 0, 0] : List ℤ).get i).toNat) =
      ![1, 0, 0, 0] := by
    funext i
    fin_cases i <;> rfl
  exact (congrArg (actualMixed (g := 0) (n := 4) (by decide) 0) h).trans
    FourMarked.actual_four

theorem four_permutation (d : List ℤ) (hn : d.length = 4)
    (hp : ∀ a ∈ d, 0 ≤ a) (hs : d.sum = 1) : d.Perm [1, 0, 0, 0] := by
  rcases d with _|⟨a,_|⟨b,_|⟨c,_|⟨e,_|⟨f,l⟩⟩⟩⟩⟩ <;> simp at hn
  simp at hp hs
  have h : (a = 1 ∧ b = 0 ∧ c = 0 ∧ e = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ e = 0) ∨
      (a = 0 ∧ b = 0 ∧ c = 1 ∧ e = 0) ∨ (a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 1) := by omega
  rcases h with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩ <;>
    decide

theorem geometricPsi_four_all (d : List ℤ) (hn : d.length = 4) :
    geometricPsi 0 d = if (∀ a ∈ d, 0 ≤ a) ∧ d.sum = 1 then 1 else 0 := by
  split
  next h =>
    exact (geometricPsi_symmetry 0 _ _ (four_permutation d hn h.1 h.2)).trans geometricPsi_four
  next h =>
    apply geometricPsi_vanish
    by_cases hp : ∀ a ∈ d, 0 ≤ a
    · exact Or.inr (Or.inr (by have := mt (And.intro hp) h; omega))
    push Not at hp
    exact Or.inr (Or.inl hp)


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
