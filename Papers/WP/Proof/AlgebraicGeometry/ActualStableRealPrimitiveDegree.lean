import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPrimitiveString
import Papers.WP.Proof.Intersection.PrimitivePositivity

/-! Reduction to positive genus samples with every exponent at least two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Analysis.DifferentialPolynomials

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

namespace Descendant

variable (P : WP.PsiTheory)
theorem use_permutation {g : ℕ} {d e : List ℤ} (h : d.Perm e)
    (he : geometricPsi g e = P.psi g e) : geometricPsi g d = P.psi g d :=
  (geometricPsi_symmetry g d e h).trans (he.trans (P.symmetry g d e h).symm)

theorem initial {g : ℕ} {d : List ℤ} (hs : WP.Stable g d.length)
    (hn : ∀ i ∈ d, 0 ≤ i) (hd : d.sum = 3 * (g : ℤ) - 3 + d.length)
    (hc : 2 * g + d.length ≤ 3) : geometricPsi g d = P.psi g d := by
  unfold WP.Stable at hs
  rcases (show g = 0 ∧ d.length = 3 ∨ g = 1 ∧ d.length = 1 by omega) with
    ⟨rfl,hl⟩|⟨rfl,hl⟩
  · have h := WP.eq_replicate_zero_of_nonneg_sum d hn (by omega)
    rw [hl] at h
    rw [h]
    exact geometricPsi_base_zero.trans P.base₀.symm
  obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp hl
  have hm : m = 1 := by simpa using hd
  rw [hm,geometricPsi_base_one,P.base₁]

theorem reduce (H : Dilaton) (g : ℕ) (d : List ℤ)
    (ih : ∀ e : List ℤ, e.length < d.length → geometricPsi g e = P.psi g e)
    (hc : (∀ i ∈ d, 2 ≤ i) → d.sum = 3 * (g : ℤ) - 3 + d.length → 2 ≤ g →
      geometricPsi g d = P.psi g d) : geometricPsi g d = P.psi g d := by
  by_cases hv : ¬ WP.Stable g d.length ∨ (∃ i ∈ d, i < 0) ∨
      d.sum ≠ 3 * (g : ℤ) - 3 + d.length
  · exact (geometricPsi_vanish g d hv).trans (P.vanish g d hv).symm
  push Not at hv
  obtain ⟨hs,hn,hd⟩ := hv
  by_cases h : 2 * g + d.length ≤ 3
  · exact initial P hs hn hd h
  by_cases hz : 0 ∈ d
  · let T := d.erase 0
    have hp : d.Perm (0 :: T) := List.perm_cons_erase hz
    have ht : T.length + 1 = d.length := hp.length_eq.symm
    apply use_permutation P hp
    exact insert_zero P g T (by unfold WP.Stable; omega) fun e he => ih e (by omega)
  by_cases ho : 1 ∈ d
  · let T := d.erase 1
    have hp : d.Perm (1 :: T) := List.perm_cons_erase ho
    have ht : T.length + 1 = d.length := hp.length_eq.symm
    have st : WP.Stable g T.length := by unfold WP.Stable; omega
    apply use_permutation P hp
    rw [H g T st,P.dilaton g T st,ih T (by omega)]
  have hm : ∀ i ∈ d, 2 ≤ i := by
    intro i hi
    have h₀ : i ≠ 0 := fun h' => hz (h' ▸ hi)
    have h₁ : i ≠ 1 := fun h' => ho (h' ▸ hi)
    have := hn i hi
    omega
  have h₂ := twice d hm
  exact hc hm hd (by omega)

end Descendant

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
