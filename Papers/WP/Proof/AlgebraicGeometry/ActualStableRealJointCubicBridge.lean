import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThroughTwo

/-! The genus-three agreement supplies DVV, measured volumes, and the first boundary layer. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.Analysis.DifferentialPolynomials WP.V5.GenuineChildCut
open Cutting

def Agree (P : PsiTheory) : Prop := ∀ d : List ℤ, geometricPsi 3 d = P.psi 3 d

theorem psi_through_three (P : PsiTheory) (h : Agree P) {g : ℕ} (hg : g ≤ 3) :
    geometricPsi g = P.psi g := by
  rcases hg.eq_or_lt with rfl | ht
  · exact funext h
  exact psi_through_two P (by omega)

theorem actual_dvv_three (P : PsiTheory) (h : Agree P)
    (pivot : ℕ) (d : List ℤ) (h₀ : ∀ k ∈ d, 0 ≤ k)
    (hc : 2 ≤ complexity 3 (d.length + 1)) :
    weighted geometricPsi 3 ((pivot : ℤ) :: d) = dvvRHS geometricPsi 3 pivot d := by
  have hw {g : ℕ} (hg : g ≤ 3) (e : List ℤ) :
      weighted geometricPsi g e = weighted P.psi g e :=
    congrArg (doubleWeight e * ·) (congrFun (psi_through_three P h hg) e)
  rw [hw (le_refl 3), P.dvv 3 pivot d h₀ hc, dvvRHS, dvvRHS]
  simp only [hw (le_refl 3), hw (show 3 - 1 ≤ 3 by decide)]
  congr 2
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun I _ => ?_
  have hj' : j ≤ 3 := Finset.mem_range_succ_iff.mp hj
  rw [hw hj', hw (Nat.sub_le 3 j)]

theorem actual_volume_three (P : PsiTheory) (h : Agree P) {n : ℕ}
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    (actualWPModuliMeasure 3 n L Set.univ).toReal = boundaryValue 3 n L :=
  measured_of_agreement P (funext h) (by unfold WP.Stable; omega) L hL

def FromFour : Prop :=
  ∀ (g : ℕ) (m : ℤ) (d : List ℤ), 4 ≤ g → 2 ≤ m → (∀ i ∈ d, 2 ≤ i ∧ i ≤ m) →
    (m :: d).sum = 3 * (g : ℤ) - 3 + (m :: d).length →
    let L := (m + 1) :: d
    (2 * (g : ℝ) + L.length - 1) * geometricPsi g (0 :: L) =
      Descendant.boundary geometricPsi g L

theorem higher_split : HigherBoundary ↔ Agree topologicalPsiTheory ∧ FromFour := by
  constructor
  · intro h
    have he := geometricPsi_compare topologicalPsiTheory (actual_boundary_from_three.mpr h)
    exact ⟨congrFun (congrFun he 3), fun g m d hg => h g m d (by omega)⟩
  rintro ⟨ha, hf⟩ g m d hg hm hd hs
  rcases hg.eq_or_lt with rfl | ht
  · have hl : Descendant.Lower topologicalPsiTheory 3 :=
      fun j hj => congrFun (psi_through_two topologicalPsiTheory (g := j) (by omega))
    dsimp only
    rw [ha, Descendant.lower_boundary topologicalPsiTheory 3 (by decide) hl]
    apply Descendant.numerical_boundary topologicalPsiTheory 3 (by decide)
    intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    exact (hd i h).1
  exact hf g m d ht hm hd hs

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
