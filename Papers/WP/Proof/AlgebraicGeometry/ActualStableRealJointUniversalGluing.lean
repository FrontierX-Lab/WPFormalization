import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalHighest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalSecond
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointUniversalDegrees

/-! Direct gluing equations with a single exceptional exponent. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

open PowerSeries

open Descendant WP.Analysis.DifferentialPolynomials

variable (P : PsiTheory)

theorem single (g : ℕ) (hg : 3 ≤ g) :
    geometricPsi g [3 * (g : ℤ) - 2] = P.psi g [3 * (g : ℤ) - 2] :=
  single_of_injective eval_injective P g hg

theorem pair (g : ℕ) (hg : 3 ≤ g) :
    geometricPsi g [2,3 * (g : ℤ) - 3] = P.psi g [2,3 * (g : ℤ) - 3] :=
  pair_of_injective eval_injective P g hg

theorem narrow_agree (g : ℕ) (d : List ℤ) (hd : Narrow d) :
    geometricPsi g d = P.psi g d := by
  by_cases hg : g ≤ 2
  · exact congrFun (Cutting.psi_through_two P hg) d
  have hg' : 3 ≤ g := by omega
  refine narrow_induction P g hg' ?_ d hd
  intro m n hm hb ht
  obtain ⟨a,b,c,_⟩ := top_four P g hg'
  rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ n = 0 ∨ n = 1 by omega)
    with rfl|rfl|rfl|rfl|rfl
  · dsimp only at a
    rw [show 3*g-3 = n+1 by omega,List.replicate_succ] at a
    exact a
  · rw [show 3*g-3-2 = n by omega] at b
    exact b
  · rw [show 3*g-3-3 = n by omega] at c
    exact c
  · rw [show m = 3 * (g : ℤ) - 2 by omega]
    exact single P g hg'
  · rw [show m = 3 * (g : ℤ) - 3 by omega]
    exact use_permutation P (List.Perm.swap _ _ []) (pair P g hg')

theorem narrow_boundary (g : ℕ) (L : List ℤ) (h : Narrow L) :
    boundary geometricPsi g L = boundary P.psi g L := by
  rw [boundary,boundary,narrow_agree P _ _ (h.zeros 4)]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro I _
  rw [narrow_agree P j _ ((h.select I).zeros 2),
    narrow_agree P (g-j) _ ((h.select _).zeros 2)]

theorem from_four_twos (g : ℕ) (m : ℤ) (d : List ℤ) (hg : 4 ≤ g) (hm : 2 ≤ m)
    (hd : ∀ i ∈ d, i = 2) (hb : m ≤ 3 ∨ d.length ≤ 1) :
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) =
      boundary geometricPsi g L := by
  let L := (m + 1) :: d
  have h : Narrow L := by
    dsimp [L]
    rw [List.eq_replicate_of_mem hd]
    exact narrow_twos _ _ (by omega)
  let T := topologicalPsiTheory
  change (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) = boundary geometricPsi g L
  rw [narrow_agree T g (0 :: L) (h.zeros 1),narrow_boundary T g L h]
  apply numerical_boundary T g (by omega) L
  intro i hi
  rcases List.mem_cons.mp hi with rfl|ht
  · omega
  exact (hd i ht).ge

/-- Exact remaining tests after removing the one-exception families. -/
def Remaining : Prop :=
  ∀ (g : ℕ) (m : ℤ) (d : List ℤ), 4 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    ((∃ i ∈ d, 3 ≤ i) ∨ (4 ≤ m ∧ 2 ≤ d.length)) →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) =
      boundary geometricPsi g L

theorem from_four_iff : Cubic.FromFour ↔ Remaining := by
  refine ⟨fun h g m d hg hm hd hs _ => h g m d hg hm hd hs,?_⟩
  intro h g m d hg hm hd hs
  by_cases hr : (∃ i ∈ d, 3 ≤ i) ∨ (4 ≤ m ∧ 2 ≤ d.length)
  · exact h g m d hg hm hd hs hr
  push Not at hr
  refine from_four_twos g m d hg hm ?_ (by omega)
  intro i hi
  have := hd i hi
  have := hr.1 i hi
  omega

theorem higher_iff : Cutting.HigherBoundary ↔ Cubic.FourFour ∧ Remaining := by
  rw [Cubic.higher_iff_pivot,from_four_iff]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Universal

end
