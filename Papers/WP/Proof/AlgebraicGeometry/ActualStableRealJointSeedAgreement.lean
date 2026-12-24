import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointSeedModel

/-! All signed geometric genus-two values reduce to the three primitive integrals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant

open WP.AlgebraicGeometry.MarkedCurves.Clutch


open WP.Analysis.DifferentialPolynomials
local notation "T" => topologicalPsiTheory

theorem classify_two (d : List ℤ) (hm : ∀ k ∈ d, 2 ≤ k)
    (hd : d.sum = 3 * (2 : ℤ) - 3 + d.length) :
    d = [4] ∨ d = [2,3] ∨ d = [3,2] ∨ d = [2,2,2] := by
  have hf := twice d hm
  have hn : d.length ≤ 3 := by omega
  match d with
  | [] => simp at hd
  | [a] =>
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hd
    exact .inl (by have : a = 4 := by omega
                   rw [this])
  | [a,b] =>
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hd
    rcases (show a = 2 ∧ b = 3 ∨ a = 3 ∧ b = 2 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
  | [a,b,c] =>
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    have hc := hm c (by simp)
    simp only [List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at hd
    obtain ⟨rfl,rfl,rfl⟩ : a = 2 ∧ b = 2 ∧ c = 2 := by omega
    exact .inr (.inr (.inr rfl))
  | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_cons] at hn
    omega

theorem agree_two (H : SeedIntegrals) (d : List ℤ) : geometricPsi 2 d = (T).psi 2 d := by
  obtain ⟨h₁,h₂,h₃⟩ := seed_values.mp H
  suffices ∀ n, ∀ L : List ℤ, L.length = n → geometricPsi 2 L = (T).psi 2 L from
    this d.length d rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro L hL
    refine reduce (T) geometricPsi_dilaton 2 L
      (fun e he => ih e.length (he.trans_eq hL) e rfl) ?_
    intro hm hd _
    rcases classify_two L hm hd with rfl|rfl|rfl|rfl
    · exact h₁.trans model_four.symm
    · exact h₂.trans model_pair.symm
    · exact use_permutation (T) (List.Perm.swap _ _ _) (h₂.trans model_pair.symm)
    · exact h₃.trans model_triple.symm

theorem agree_through_two (H : SeedIntegrals) {g : ℕ} (hg : g ≤ 2) (d : List ℤ) :
    WP.weighted geometricPsi g d = WP.weighted (T).psi g d := by
  rcases hg.eq_or_lt with rfl|h
  · exact congrArg (WP.doubleWeight d * ·) (agree_two H d)
  exact congrArg (WP.doubleWeight d * ·) (lower_two g h d)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Descendant
