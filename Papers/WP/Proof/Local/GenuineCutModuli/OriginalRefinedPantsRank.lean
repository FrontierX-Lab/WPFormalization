import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeRefinedComponent
import Papers.WP.Proof.Local.GenuineCutModuli.CutFNDimensions

/-! The actual finer pants cut has exactly the original coordinate rank
inside each marked old chamber, counting all its inherited new cuffs. -/

noncomputable section
set_option autoImplicit false

open Set WP.External
open scoped BigOperators

namespace WP.V5.GenuineChildCut

open WP.V5.Local.Statements WP.V5.Critical.DisjointPants.RefinedComponent

/-- An actual trivalent refinement has exactly the full cut rank inside
each old chamber. In particular an attached pair of pants acquires zero
additional cuffs. -/
theorem actual_refined_pants_cuff_count
    {n r q : ℕ} {D : MulticurveCutData n r} {E : MulticurveCutData n q}
    {ι : Fin q ↪ Fin r} (R : D.Gluing ι E) (c : Fin E.components)
    (hStable : WP.Stable (E.genus c) (E.boundaryCount c))
    (hFine : ∀ w, D.genus w = 0 ∧ D.boundaryCount w = 3) :
    Fintype.card (Edge R c) = pantsDimension (E.genus c) (E.boundaryCount c) := by
  let C := descriptor R c
  have hTrivalent (w : Fin C.components) : C.genus w = 0 ∧ C.boundaryCount w = 3 := by
    have hEq : C.boundaryCount w = D.boundaryCount (fineVertex R c w) := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (boundaryIndex R c w)
    exact ⟨(hFine _).1,hEq.trans (hFine _).2⟩
  have hLocal (w : Fin C.components) : WP.Stable (C.genus w) (C.boundaryCount w) := by
    rw [(hTrivalent w).1,(hTrivalent w).2]
    decide
  have h := pantsDimension_cut_add C hStable hLocal (descriptor_genus_euler R c)
  have hZero (w : Fin C.components) : pantsDimension (C.genus w) (C.boundaryCount w) = 0 := by
    rw [(hTrivalent w).1,(hTrivalent w).2]
    rfl
  simpa only [hZero,Finset.sum_const_zero,add_zero] using h.symm

end WP.V5.GenuineChildCut
