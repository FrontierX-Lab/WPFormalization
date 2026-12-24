import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointNineSolve

/-! A complete genus-four test set in the original higher-genus boundary problem. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic

open Descendant WP.Analysis.DifferentialPolynomials

theorem agree (h : Cubic.FourFour) (hs : Nine) (P : PsiTheory) (d : List ℤ) :
    geometricPsi 4 d = P.psi 4 d :=
  of_top P (solve _ (fixed P) (system P h hs) (evaluate_zero P)) d

theorem genus_four (h : Cubic.FourFour) (hs : Nine)
    (m : ℤ) (d : List ℤ) (hm : 2 ≤ m) (hd : ∀ i ∈ d, 2 ≤ i ∧ i ≤ m) : test m d := by
  let P := topologicalPsiTheory
  have hl : Lower P 4 := fun j hj => congrFun
    (Cubic.psi_through_three P ((Cubic.agreement_iff_pivot P).mpr h) (g := j) (by omega))
  unfold test
  dsimp only
  rw [agree h hs P,lower_boundary P 4 (by decide) hl]
  apply numerical_boundary P 4 (by decide)
  intro i hi
  rcases List.mem_cons.mp hi with rfl|ht
  · omega
  exact (hd i ht).1

def FromFive : Prop :=
  ∀ (g : ℕ) (m : ℤ) (d : List ℤ), 5 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    ((∃ i ∈ d, 3 ≤ i) ∨ (4 ≤ m ∧ 2 ≤ d.length)) →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) =
      boundary geometricPsi g L

theorem higher_iff : Cutting.HigherBoundary ↔ Cubic.FourFour ∧ Nine ∧ FromFive := by
  rw [Universal.higher_iff]
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨h,nine_of_all (Universal.from_four_iff.mpr hf),fun g m d hg => hf g m d (by omega)⟩
  rintro ⟨h,hs,hf⟩
  refine ⟨h,?_⟩
  intro g m d hg hm hd ht hr
  rcases hg.eq_or_lt with rfl|hg'
  · exact genus_four h hs m d hm hd
  exact hf g m d hg' hm hd ht hr

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Quartic
